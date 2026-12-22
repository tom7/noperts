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

theorem facet_sgn_neg_of_det_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (Y : Fin 7 → Fin 3 → ℝ)
    (hY : ∀ i, frameY x 1 0 2 6 i = Y i)
    (t : Fin 9) (j1 j2 j3 w a b : Fin 7)
    (hj1 : j1 ∈ s0x_S24 t) (hj2 : j2 ∈ s0x_S24 t) (hj3 : j3 ∈ s0x_S24 t) (hw : w ∉ s0x_S24 t)
    (hdet : 0 < (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y a - Y b]).det *
        (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det) :
    0 > ⟪F.N t, x a - x b⟫ := by
  have heq := facet_inner_det_eq F hE Y hY t j1 j2 j3 w a b hj1 hj2 hj3
  have hfw : F.f t (x w) < 0 := F.neg t w hw
  have hdw_ne : (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdet; exact lt_irrefl 0 hdet
  have hdw2 : 0 < (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det ^ 2 :=
    sq_pos_of_ne_zero hdw_ne
  have hmul : ⟪F.N t, x a - x b⟫ *
      (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det ^ 2 < 0 := by
    calc ⟪F.N t, x a - x b⟫ * (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det ^ 2
        = (⟪F.N t, x a - x b⟫ * (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det) *
            (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det := by ring
      _ = F.f t (x w) * ((Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y a - Y b]).det *
            (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det) := by rw [heq]; ring
      _ < 0 := mul_neg_of_neg_of_pos hfw hdet
  exact neg_of_mul_neg_left hmul hdw2.le

theorem facet_sgn_pos_of_det_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (Y : Fin 7 → Fin 3 → ℝ)
    (hY : ∀ i, frameY x 1 0 2 6 i = Y i)
    (t : Fin 9) (j1 j2 j3 w a b : Fin 7)
    (hj1 : j1 ∈ s0x_S24 t) (hj2 : j2 ∈ s0x_S24 t) (hj3 : j3 ∈ s0x_S24 t) (hw : w ∉ s0x_S24 t)
    (hdet : (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y a - Y b]).det *
        (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det < 0) :
    0 < ⟪F.N t, x a - x b⟫ := by
  have heq := facet_inner_det_eq F hE Y hY t j1 j2 j3 w a b hj1 hj2 hj3
  have hfw : F.f t (x w) < 0 := F.neg t w hw
  have hdw_ne : (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdet; exact lt_irrefl 0 hdet
  have hdw2 : 0 < (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det ^ 2 :=
    sq_pos_of_ne_zero hdw_ne
  have hmul : 0 < ⟪F.N t, x a - x b⟫ *
      (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det ^ 2 := by
    calc 0 < F.f t (x w) * ((Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y a - Y b]).det *
            (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det) :=
          mul_pos_of_neg_of_neg hfw hdet
      _ = (⟪F.N t, x a - x b⟫ * (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det) *
            (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det := by
          rw [← mul_assoc, ← heq]
      _ = ⟪F.N t, x a - x b⟫ * (Matrix.of ![Y j2 - Y j1, Y j3 - Y j1, Y w - Y j1]).det ^ 2 := by ring
  exact pos_of_mul_pos_left hmul hdw2.le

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

/-- **L2 (circuit `DualOK`):** if `R` are symmetric `3×3` matrices, `circuitBeta R pi s c ≥ 0` on
every `c ∉ range pi`, and `0 < circuitBeta R pi s d` for some diagonal `d ∈ {0, 1, 2}`, then
`DualOK (∑ i, α_i * R_i)` via `universal_det_identity` and `dualOK_of_sq` (left branch). -/
theorem circuit_dualOK {m : ℕ} (R : Fin (m + 1) → Fin 3 → Fin 3 → ℝ)
    (hsym : ∀ i a b, R i a b = R i b a)
    (pi : Fin m → Fin 6) (s : ℝ)
    (hbeta_nonneg : ∀ c : Fin 6, (∀ p : Fin m, pi p ≠ c) → 0 ≤ circuitBeta R pi s c)
    (hdiag_pos : ∃ d : Fin 3, 0 < circuitBeta R pi s ⟨d.val, by omega⟩) :
    DualOK (fun a b => ∑ i : Fin (m + 1), circuitAlpha R pi s i * R i a b) := by
  let S : Fin 3 → Fin 3 → ℝ := fun a b => ∑ i : Fin (m + 1), circuitAlpha R pi s i * R i a b
  have hS_sym : ∀ a b, S a b = S b a := fun a b => by
    simp only [S]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsym i a b]
  have hPi_zero : ∀ p : Fin m, circuitBeta R pi s (pi p) = 0 := by
    intro p
    let v : Fin (m + 1) → (Fin m → ℝ) := fun i q => symCoords (R i) (pi q)
    have hid := universal_det_identity v
    have hid_p := congrFun hid p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hid_p
    calc circuitBeta R pi s (pi p)
        = ∑ i : Fin (m + 1), s * ((-1 : ℝ) ^ (i : ℕ) * (Matrix.of (v ∘ i.succAbove)).det * v i p) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [circuitAlpha, v, Function.comp_def]
          ring
      _ = s * ∑ i : Fin (m + 1), (-1 : ℝ) ^ (i : ℕ) * (Matrix.of (v ∘ i.succAbove)).det * v i p := by
          rw [← Finset.mul_sum]
      _ = 0 := by rw [hid_p, mul_zero]
  have hcoord_nonneg : ∀ c : Fin 6, 0 ≤ symCoords S c := by
    intro c
    rw [symCoords_linear_comb]
    by_cases hmem : ∃ p : Fin m, pi p = c
    · obtain ⟨p, rfl⟩ := hmem
      exact (hPi_zero p).ge
    · push Not at hmem
      exact hbeta_nonneg c hmem
  apply dualOK_of_sq S
  · intro a
    have h := hcoord_nonneg ⟨a.val, by omega⟩
    fin_cases a <;> simpa [symCoords] using h
  · obtain ⟨d, hd⟩ := hdiag_pos
    refine ⟨d, ?_⟩
    dsimp only [circuitBeta] at hd
    rw [← symCoords_linear_comb] at hd
    fin_cases d <;> simpa [symCoords] using hd
  · intro a b hab
    left
    fin_cases a <;> fin_cases b <;> dsimp at hab ⊢ <;> simp at hab
    · have h := hcoord_nonneg 3; simp [symCoords] at h; linarith
    · have h := hcoord_nonneg 4; simp [symCoords] at h; linarith
    · have h := hcoord_nonneg 3; simp [symCoords] at h; rw [hS_sym 1 0]; linarith
    · have h := hcoord_nonneg 5; simp [symCoords] at h; linarith
    · have h := hcoord_nonneg 4; simp [symCoords] at h; rw [hS_sym 2 0]; linarith
    · have h := hcoord_nonneg 5; simp [symCoords] at h; rw [hS_sym 2 1]; linarith

end L2

/-! ### Frame helpers for general `Y` -/

section FrameY

theorem det_ne_of {x : Fin 7 → ℝ³} (Y : Fin 7 → Fin 3 → ℝ)
    (hY : ∀ i, frameY x 1 0 2 6 i = Y i) (hY0 : Y 0 = ![1, 0, 0]) :
    (frameE x 1 0 2 6).det ≠ 0 := by
  intro h
  have h0 := hY 0
  have : (frameE x 1 0 2 6)⁻¹ = 0 := by
    rw [Matrix.nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero, not_not]; exact h)]
  rw [frameY, this, Matrix.zero_mulVec] at h0
  have h1 := congrFun h0 0
  rw [hY0] at h1
  norm_num at h1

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

/-- **Cell theorem around `k00836` (`OB1-K836-CELL-SPEC.md`).**
Every type-24 solid `x` whose corner frame at vertex 1 (`0, 2, 6`) satisfies `K836Cell Y` and has
nonpositive off-diagonal frame Gram entries (an OB1 metric) is Rupert. -/
theorem k836cell_rupert {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (Y : Fin 7 → Fin 3 → ℝ)
    (hY : ∀ i, frameY x 1 0 2 6 i = Y i)
    (hfr : Y 0 = ![1, 0, 0] ∧ Y 1 = 0 ∧ Y 2 = ![0, 1, 0] ∧ Y 6 = ![0, 0, 1])
    (hcell : K836Cell Y)
    (hGo : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0) :
    IsRupert (univ.image x) := by
  rcases hfr with ⟨hY0, hY1, hY2, hY6⟩
  have hE : (frameE x 1 0 2 6).det ≠ 0 := det_ne_of Y hY hY0
  have hinj : Function.Injective x := EdgeViewLink.inj_of_fac24 F
  have hYf : frameY x 1 0 2 6 = Y := funext hY
  rcases hcell with
    ⟨⟨hp0_ρ, hp0_q0, hp0_σ, hp0_s0⟩,
     ⟨hp1_ρ, hp1_q0, hp1_σ, hp1_s0⟩,
     ⟨hp2_ρ, hp2_q0, hp2_σ, hp2_s0⟩,
     ⟨hp3_ρ, hp3_q0, hp3_σ, hp3_s0⟩,
     ⟨hp4_ρ, hp4_q0, hp4_σ, hp4_s0⟩,
     hIF5, hIF7, hIF8, hIR0, hIR1, hIR3, hIR4,
     hα1, hβ1_0, hβ1_3, hβ1_4,
     hα2, hβ2_0, hβ2_1, hβ2_3, hβ2_5, hβ2_diag,
     hα3, hβ3_0, hβ3_1, hβ3_2, hβ3_5, hβ3_diag⟩
  have hleaf : ∀ _j : Unit, (∀ o : Fin 4, 0 < pairG (frameGram x 1 0 2 6) (MrowY Y o)) →
      IsRupert (univ.image x) := by
    intro _ h
    have hF5 : 0 > ⟪F.N 5, x 5 - x 0⟫ :=
      facet_sgn_neg_of_det_pos F hE Y hY 5 1 2 6 0 5 0
        (by decide) (by decide) (by decide) (by decide) hIF5
    have hF7 : 0 < ⟪F.N 7, x 5 - x 0⟫ :=
      facet_sgn_pos_of_det_neg F hE Y hY 7 2 3 6 0 5 0
        (by decide) (by decide) (by decide) (by decide) hIF7
    have hF8 : 0 < ⟪F.N 8, x 5 - x 0⟫ :=
      facet_sgn_pos_of_det_neg F hE Y hY 8 3 4 6 0 5 0
        (by decide) (by decide) (by decide) (by decide) hIF8
    have hd2 : 0 < (frameE x 1 0 2 6).det ^ 2 := sq_pos_of_ne_zero hE
    have hdet_mul : ∀ a b c d e f : Fin 7,
        Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) *
          Minimality.det3 (x a - x b) (x c - x d) (x e - x f) =
        (frameE x 1 0 2 6).det ^ 2 *
          ((Matrix.of ![Y 0 - Y 1, Y 2 - Y 1, Y 6 - Y 1]).det *
            (Matrix.of ![Y a - Y b, Y c - Y d, Y e - Y f]).det) := by
      intro a b c d e f
      rw [det3_of hE Y hY 0 1 2 1 6 1, det3_of hE Y hY a b c d e f]
      ring
    have hR0 : 0 > Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) *
        Minimality.det3 (x 4 - x 0) (x 2 - x 6) (x 5 - x 0) := by
      rw [hdet_mul]; exact mul_neg_of_pos_of_neg hd2 hIR0
    have hR1 : 0 > Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) *
        Minimality.det3 (x 6 - x 4) (x 2 - x 6) (x 5 - x 0) := by
      rw [hdet_mul]; exact mul_neg_of_pos_of_neg hd2 hIR1
    have hR3 : 0 < Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) *
        Minimality.det3 (x 5 - x 2) (x 2 - x 6) (x 5 - x 0) := by
      rw [hdet_mul]; exact mul_pos hd2 hIR3
    have hR4 : 0 > Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) *
        Minimality.det3 (x 0 - x 5) (x 2 - x 6) (x 3 - x 0) := by
      rw [hdet_mul]; exact mul_neg_of_pos_of_neg hd2 hIR4
    have hrows : rows_04625_62_5p_at05m3m1p x 1 0 2 6 = MrowY Y := by
      funext o; fin_cases o <;> simp [rows_04625_62_5p_at05m3m1p, MrowY, hYf]
    exact edgeLeaf_04625_62_5p_at05m3m1p F 1 0 2 6 hE hF5 hF7 hF8 hR0 hR1 hR3 hR4
      (by rw [hrows]; exact h)
  refine ob1_frame_cover (IsRupert (univ.image x)) x 1 0 2 6 hE hGo (ν := Empty)
    (fun i => i.elim) (fun i => i.elim) (ι := Fin 5) (C5 Y) ?_ (κ := Unit)
    (fun _ => Fin 4) (fun _ o => MrowY Y o) hleaf ?_
  · intro t
    fin_cases t
    · exact pivLeaf_poly x 1 0 2 6 hE hinj (k := 5) (by norm_num) cA cA_inj
        (rhoT Y 0) (sigT Y 0) qA qA (by rw [hYf]; exact hp0_ρ) (by rw [hYf]; exact hp0_q0)
        (by rw [hYf]; exact hp0_σ) (by rw [hYf]; exact hp0_s0)
    · exact pivLeaf_poly x 1 0 2 6 hE hinj (k := 4) (by norm_num) cB cB_inj
        (rhoT Y 1) (sigT Y 1) qB qB (by rw [hYf]; exact hp1_ρ) (by rw [hYf]; exact hp1_q0)
        (by rw [hYf]; exact hp1_σ) (by rw [hYf]; exact hp1_s0)
    · exact pivLeaf_poly x 1 0 2 6 hE hinj (k := 4) (by norm_num) cB cB_inj
        (rhoT Y 2) (sigT Y 2) qB qB (by rw [hYf]; exact hp2_ρ) (by rw [hYf]; exact hp2_q0)
        (by rw [hYf]; exact hp2_σ) (by rw [hYf]; exact hp2_s0)
    · exact pivLeaf_poly x 1 0 2 6 hE hinj (k := 4) (by norm_num) cC cC_inj
        (rhoT Y 3) (sigT Y 3) qC qC (by rw [hYf]; exact hp3_ρ) (by rw [hYf]; exact hp3_q0)
        (by rw [hYf]; exact hp3_σ) (by rw [hYf]; exact hp3_s0)
    · exact pivLeaf_poly x 1 0 2 6 hE hinj (k := 6) (by norm_num) cD cD_inj
        (rhoT Y 4) (sigT Y 4) qD qD (by rw [hYf]; exact hp4_ρ) (by rw [hYf]; exact hp4_q0)
        (by rw [hYf]; exact hp4_σ) (by rw [hYf]; exact hp4_s0)
  · intro e
    obtain ⟨o, rfl⟩ : ∃ o : Fin 4, e = fun _ => o := ⟨e (), funext fun _ => rfl⟩
    fin_cases o
    · -- e0: MrowY Y 0 = symOuter (Y 5 - Y 0) (Y 5 - Y 0), DualOK by right branch of dualOK_of_sq
      refine ⟨0, fun _ => 1, fun i => i.elim, fun _ => le_rfl, fun _ => zero_le_one,
        fun i => i.elim, ?_⟩
      have hu0 : Y 5 0 - 1 ≠ 0 := by
        have hdet_eq : (Matrix.of ![Y 2 - Y 1, Y 6 - Y 1, Y 5 - Y 0]).det *
            (Matrix.of ![Y 2 - Y 1, Y 6 - Y 1, Y 0 - Y 1]).det = Y 5 0 - 1 := by
          rw [hY0, hY1, hY2, hY6]
          simp only [Matrix.det_fin_three, Matrix.of_apply, Pi.sub_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
          ring
        rw [hdet_eq] at hIF5
        exact hIF5.ne'
      have hok : DualOK (symOuter (Y 5 - Y 0) (Y 5 - Y 0)) := by
        apply dualOK_of_sq
        · intro a
          simp only [symOuter, Pi.sub_apply]
          have hsq : 0 ≤ (Y 5 a - Y 0 a) ^ 2 := sq_nonneg _
          linarith
        · refine ⟨0, ?_⟩
          simp only [symOuter, Pi.sub_apply, hY0, Matrix.cons_val_zero]
          have hsq : 0 < (Y 5 0 - 1) ^ 2 := sq_pos_of_ne_zero hu0
          linarith
        · intro a b _
          right
          simp only [symOuter]
          exact le_of_eq (by ring)
      convert hok using 1
      ext a b; simp [MrowY]
    · -- e1: B = {0, 3, 4} (triples 436, 741, 904), Pi = ![1, 2, 5]
      let α := circuitAlpha (rowsE1 Y) piE1 (-1)
      refine ⟨![α 0, 0, 0, α 1, α 2], fun _ => α 3, fun i => i.elim, ?_, ?_, fun i => i.elim, ?_⟩
      · intro t; fin_cases t <;> first | exact le_rfl | exact hα1 _
      · intro _; exact hα1 3
      · have hok : DualOK (fun a b => ∑ i : Fin 4, α i * rowsE1 Y i a b) := by
          refine circuit_dualOK (rowsE1 Y) ?_ piE1 (-1) ?_ ⟨0, hβ1_0⟩
          · intro i a b; fin_cases i <;> first | exact pivC_symm _ _ a b | exact symOuter_symm _ _ a b
          · intro c hc
            fin_cases c
            · exact hβ1_0.le
            · exact absurd rfl (hc 0)
            · exact absurd rfl (hc 1)
            · exact hβ1_3
            · exact hβ1_4
            · exact absurd rfl (hc 2)
        convert hok using 1
        ext a b
        simp only [Fin.sum_univ_five, Fin.sum_univ_four, Fintype.sum_unique, Fintype.sum_empty,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, rowsE1, zero_mul, add_zero,
          sub_zero]
        rfl
    · -- e2: B = {1, 2} (triples 574, 591), Pi = ![2, 4]
      let α := circuitAlpha (rowsE2 Y) piE2 (-1)
      refine ⟨![0, α 0, α 1, 0, 0], fun _ => α 2, fun i => i.elim, ?_, ?_, fun i => i.elim, ?_⟩
      · intro t; fin_cases t <;> first | exact le_rfl | exact hα2 _
      · intro _; exact hα2 2
      · have hok : DualOK (fun a b => ∑ i : Fin 3, α i * rowsE2 Y i a b) := by
          refine circuit_dualOK (rowsE2 Y) ?_ piE2 (-1) ?_ ?_
          · intro i a b; fin_cases i <;> first | exact pivC_symm _ _ a b | exact symOuter_symm _ _ a b
          · intro c hc
            fin_cases c
            · exact hβ2_0
            · exact hβ2_1
            · exact absurd rfl (hc 0)
            · exact hβ2_3
            · exact absurd rfl (hc 1)
            · exact hβ2_5
          · rcases hβ2_diag with h | h
            · exact ⟨0, h⟩
            · exact ⟨1, h⟩
        convert hok using 1
        ext a b
        simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fintype.sum_unique, Fintype.sum_empty,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, rowsE2, zero_mul, add_zero,
          zero_add, sub_zero]
        rfl
    · -- e3: B = {1, 2} (triples 574, 591), Pi = ![3, 4]
      let α := circuitAlpha (rowsE3 Y) piE3 (-1)
      refine ⟨![0, α 0, α 1, 0, 0], fun _ => α 2, fun i => i.elim, ?_, ?_, fun i => i.elim, ?_⟩
      · intro t; fin_cases t <;> first | exact le_rfl | exact hα3 _
      · intro _; exact hα3 2
      · have hok : DualOK (fun a b => ∑ i : Fin 3, α i * rowsE3 Y i a b) := by
          refine circuit_dualOK (rowsE3 Y) ?_ piE3 (-1) ?_ ?_
          · intro i a b; fin_cases i <;> first | exact pivC_symm _ _ a b | exact symOuter_symm _ _ a b
          · intro c hc
            fin_cases c
            · exact hβ3_0
            · exact hβ3_1
            · exact hβ3_2
            · exact absurd rfl (hc 0)
            · exact absurd rfl (hc 1)
            · exact hβ3_5
          · rcases hβ3_diag with h | h | h
            · exact ⟨0, h⟩
            · exact ⟨1, h⟩
            · exact ⟨2, h⟩
        convert hok using 1
        ext a b
        simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fintype.sum_unique, Fintype.sum_empty,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, rowsE3, zero_mul, add_zero,
          zero_add, sub_zero]
        rfl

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

theorem k836cell_Yd : K836Cell Yd := by
  refine ⟨pivValid_Yd_0, pivValid_Yd_1, pivValid_Yd_2, pivValid_Yd_3, pivValid_Yd_4, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Matrix.det_fin_three, Yd]
  · norm_num [Matrix.det_fin_three, Yd]
  · norm_num [Matrix.det_fin_three, Yd]
  · norm_num [Matrix.det_fin_three, Yd]
  · norm_num [Matrix.det_fin_three, Yd]
  · norm_num [Matrix.det_fin_three, Yd]
  · norm_num [Matrix.det_fin_three, Yd]
  have hα1_tac : ∀ i : Fin 4, 0 ≤ circuitAlpha (rowsE1 Yd) piE1 (-1) i := by
    intro i; fin_cases i <;>
      norm_num [circuitAlpha, rowsE1, piE1, C5, MrowY, pivC, symOuter, symCoords, rhoT, sigT,
        n26_3, n02_5, n60_4, cross3, Yd, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
        Fin.val_castSucc, Fin.val_succ]
  have hβ1_tac : ∀ c ∈ ({0, 3, 4} : Finset (Fin 6)),
      (if c = 0 then (0 < circuitBeta (rowsE1 Yd) piE1 (-1) c) else (0 ≤ circuitBeta (rowsE1 Yd) piE1 (-1) c)) := by
    intro c hc
    fin_cases c <;> simp at hc <;>
      (dsimp only [circuitBeta]; rw [Fin.sum_univ_four];
       norm_num [circuitAlpha, rowsE1, piE1, C5, MrowY, pivC, symOuter, symCoords, rhoT, sigT,
         n26_3, n02_5, n60_4, cross3, Yd, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
         Fin.val_castSucc, Fin.val_succ])
  have hα2_tac : ∀ i : Fin 3, 0 ≤ circuitAlpha (rowsE2 Yd) piE2 (-1) i := by
    intro i; fin_cases i <;>
      norm_num [circuitAlpha, rowsE2, piE2, C5, MrowY, pivC, symOuter, symCoords, rhoT, sigT,
        n26_3, n02_5, n60_4, cross3, Yd, Matrix.det_fin_two, Fin.succAbove, Fin.lt_def,
        Fin.val_castSucc, Fin.val_succ]
  have hβ2_tac : ∀ c ∈ ({0, 1, 3, 5} : Finset (Fin 6)),
      (if c = 0 then (0 < circuitBeta (rowsE2 Yd) piE2 (-1) c) else (0 ≤ circuitBeta (rowsE2 Yd) piE2 (-1) c)) := by
    intro c hc
    fin_cases c <;> simp at hc <;>
      (dsimp only [circuitBeta]; rw [Fin.sum_univ_three];
       norm_num [circuitAlpha, rowsE2, piE2, C5, MrowY, pivC, symOuter, symCoords, rhoT, sigT,
         n26_3, n02_5, n60_4, cross3, Yd, Matrix.det_fin_two, Fin.succAbove, Fin.lt_def,
         Fin.val_castSucc, Fin.val_succ])
  have hα3_tac : ∀ i : Fin 3, 0 ≤ circuitAlpha (rowsE3 Yd) piE3 (-1) i := by
    intro i; fin_cases i <;>
      norm_num [circuitAlpha, rowsE3, piE3, C5, MrowY, pivC, symOuter, symCoords, rhoT, sigT,
        n26_3, n02_5, n60_4, cross3, Yd, Matrix.det_fin_two, Fin.succAbove, Fin.lt_def,
        Fin.val_castSucc, Fin.val_succ]
  have hβ3_tac : ∀ c ∈ ({0, 1, 2, 5} : Finset (Fin 6)),
      (if c = 1 then (0 < circuitBeta (rowsE3 Yd) piE3 (-1) c) else (0 ≤ circuitBeta (rowsE3 Yd) piE3 (-1) c)) := by
    intro c hc
    fin_cases c <;> simp at hc <;>
      (dsimp only [circuitBeta]; rw [Fin.sum_univ_three];
       norm_num [circuitAlpha, rowsE3, piE3, C5, MrowY, pivC, symOuter, symCoords, rhoT, sigT,
         n26_3, n02_5, n60_4, cross3, Yd, Matrix.det_fin_two, Fin.succAbove, Fin.lt_def,
         Fin.val_castSucc, Fin.val_succ])
  refine ⟨hα1_tac, ?_, ?_, ?_, hα2_tac, ?_, ?_, ?_, ?_, Or.inl ?_, hα3_tac, ?_, ?_, ?_, ?_, Or.inr (Or.inl ?_)⟩
  · simpa using hβ1_tac 0 (by decide)
  · simpa using hβ1_tac 3 (by decide)
  · simpa using hβ1_tac 4 (by decide)
  · exact (by simpa using hβ2_tac 0 (by decide) : 0 < circuitBeta (rowsE2 Yd) piE2 (-1) 0).le
  · simpa using hβ2_tac 1 (by decide)
  · simpa using hβ2_tac 3 (by decide)
  · simpa using hβ2_tac 5 (by decide)
  · simpa using hβ2_tac 0 (by decide)
  · simpa using hβ3_tac 0 (by decide)
  · exact (by simpa using hβ3_tac 1 (by decide) : 0 < circuitBeta (rowsE3 Yd) piE3 (-1) 1).le
  · simpa using hβ3_tac 2 (by decide)
  · simpa using hβ3_tac 5 (by decide)
  · simpa using hβ3_tac 1 (by decide)

/-- Joint satisfiability of `k836cell_rupert` at `x0` / `Yd` (`F0 : S0xFac 9 s0x_S24 x0`). -/
theorem k836cell_sat_Yd :
    (∀ i, frameY x0 1 0 2 6 i = Yd i) ∧
    (Yd 0 = ![1, 0, 0] ∧ Yd 1 = 0 ∧ Yd 2 = ![0, 1, 0] ∧ Yd 6 = ![0, 0, 1]) ∧
    K836Cell Yd ∧
    (∀ a b : Fin 3, a ≠ b → frameGram x0 1 0 2 6 a b ≤ 0) := by
  refine ⟨k836_hyps.1, ⟨?_, ?_, ?_, ?_⟩, k836cell_Yd, k836_hyps.2⟩ <;>
    (ext c; fin_cases c <;> simp [Yd])

/-- A second point `Y1 ≠ Yd` inside the `h* = 7.249e-4` box (`dY3[2] = 1/2000`, `0345` coplanar). -/
noncomputable def Y1 : Fin 7 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
  ![969/1000, 119/125, 1943/2000], ![951/1000, 13/250, 983/1000],
  ![31759/31250, 123067/125000, 54309/1000000], ![0, 0, 1]]

theorem Y1_ne_Yd : Y1 ≠ Yd := by
  intro h
  have h32 := congrFun (congrFun h 3) 2
  norm_num [Y1, Yd] at h32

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

theorem k836cell_Y1 : K836Cell Y1 := by
  refine ⟨pivValid_Y1_0, pivValid_Y1_1, pivValid_Y1_2, pivValid_Y1_3, pivValid_Y1_4, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Matrix.det_fin_three, Y1]
  · norm_num [Matrix.det_fin_three, Y1]
  · norm_num [Matrix.det_fin_three, Y1]
  · norm_num [Matrix.det_fin_three, Y1]
  · norm_num [Matrix.det_fin_three, Y1]
  · norm_num [Matrix.det_fin_three, Y1]
  · norm_num [Matrix.det_fin_three, Y1]
  have hα1_tac : ∀ i : Fin 4, 0 ≤ circuitAlpha (rowsE1 Y1) piE1 (-1) i := by
    intro i; fin_cases i <;>
      norm_num [circuitAlpha, rowsE1, piE1, C5, MrowY, pivC, symOuter, symCoords, rhoT, sigT,
        n26_3, n02_5, n60_4, cross3, Y1, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
        Fin.val_castSucc, Fin.val_succ]
  have hβ1_tac : ∀ c ∈ ({0, 3, 4} : Finset (Fin 6)),
      (if c = 0 then (0 < circuitBeta (rowsE1 Y1) piE1 (-1) c) else (0 ≤ circuitBeta (rowsE1 Y1) piE1 (-1) c)) := by
    intro c hc
    fin_cases c <;> simp at hc <;>
      (dsimp only [circuitBeta]; rw [Fin.sum_univ_four];
       norm_num [circuitAlpha, rowsE1, piE1, C5, MrowY, pivC, symOuter, symCoords, rhoT, sigT,
         n26_3, n02_5, n60_4, cross3, Y1, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
         Fin.val_castSucc, Fin.val_succ])
  have hα2_tac : ∀ i : Fin 3, 0 ≤ circuitAlpha (rowsE2 Y1) piE2 (-1) i := by
    intro i; fin_cases i <;>
      norm_num [circuitAlpha, rowsE2, piE2, C5, MrowY, pivC, symOuter, symCoords, rhoT, sigT,
        n26_3, n02_5, n60_4, cross3, Y1, Matrix.det_fin_two, Fin.succAbove, Fin.lt_def,
        Fin.val_castSucc, Fin.val_succ]
  have hβ2_tac : ∀ c ∈ ({0, 1, 3, 5} : Finset (Fin 6)),
      (if c = 0 then (0 < circuitBeta (rowsE2 Y1) piE2 (-1) c) else (0 ≤ circuitBeta (rowsE2 Y1) piE2 (-1) c)) := by
    intro c hc
    fin_cases c <;> simp at hc <;>
      (dsimp only [circuitBeta]; rw [Fin.sum_univ_three];
       norm_num [circuitAlpha, rowsE2, piE2, C5, MrowY, pivC, symOuter, symCoords, rhoT, sigT,
         n26_3, n02_5, n60_4, cross3, Y1, Matrix.det_fin_two, Fin.succAbove, Fin.lt_def,
         Fin.val_castSucc, Fin.val_succ])
  have hα3_tac : ∀ i : Fin 3, 0 ≤ circuitAlpha (rowsE3 Y1) piE3 (-1) i := by
    intro i; fin_cases i <;>
      norm_num [circuitAlpha, rowsE3, piE3, C5, MrowY, pivC, symOuter, symCoords, rhoT, sigT,
        n26_3, n02_5, n60_4, cross3, Y1, Matrix.det_fin_two, Fin.succAbove, Fin.lt_def,
        Fin.val_castSucc, Fin.val_succ]
  have hβ3_tac : ∀ c ∈ ({0, 1, 2, 5} : Finset (Fin 6)),
      (if c = 1 then (0 < circuitBeta (rowsE3 Y1) piE3 (-1) c) else (0 ≤ circuitBeta (rowsE3 Y1) piE3 (-1) c)) := by
    intro c hc
    fin_cases c <;> simp at hc <;>
      (dsimp only [circuitBeta]; rw [Fin.sum_univ_three];
       norm_num [circuitAlpha, rowsE3, piE3, C5, MrowY, pivC, symOuter, symCoords, rhoT, sigT,
         n26_3, n02_5, n60_4, cross3, Y1, Matrix.det_fin_two, Fin.succAbove, Fin.lt_def,
         Fin.val_castSucc, Fin.val_succ])
  refine ⟨hα1_tac, ?_, ?_, ?_, hα2_tac, ?_, ?_, ?_, ?_, Or.inl ?_, hα3_tac, ?_, ?_, ?_, ?_, Or.inr (Or.inl ?_)⟩
  · simpa using hβ1_tac 0 (by decide)
  · simpa using hβ1_tac 3 (by decide)
  · simpa using hβ1_tac 4 (by decide)
  · exact (by simpa using hβ2_tac 0 (by decide) : 0 < circuitBeta (rowsE2 Y1) piE2 (-1) 0).le
  · simpa using hβ2_tac 1 (by decide)
  · simpa using hβ2_tac 3 (by decide)
  · simpa using hβ2_tac 5 (by decide)
  · simpa using hβ2_tac 0 (by decide)
  · simpa using hβ3_tac 0 (by decide)
  · exact (by simpa using hβ3_tac 1 (by decide) : 0 < circuitBeta (rowsE3 Y1) piE3 (-1) 1).le
  · simpa using hβ3_tac 2 (by decide)
  · simpa using hβ3_tac 5 (by decide)
  · simpa using hβ3_tac 1 (by decide)

end Sat

end Minimality.CoverOB1.K836Cell
