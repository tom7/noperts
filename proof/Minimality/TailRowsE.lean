module

public import Minimality.PStarPivot
public import Minimality.CornerEQCert

@[expose] public section

set_option autoImplicit false
-- generated per-cell lemmas (hygiene off) hide hypothesis uses from the linter
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace Minimality.TailRowsE

open scoped Topology Matrix
open Finset Filter Minimality Minimality.RimCell Minimality.T24.ResidueRows

private lemma det3_add_smul (a b u v : Fin 3 → ℝ) (ε : ℝ) :
    (Matrix.of ![a, b, u + ε • v]).det =
      (Matrix.of ![a, b, u]).det + ε * (Matrix.of ![a, b, v]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Closure of a cell cone by perturbing along a direction `d` that is strictly positive on every
vanishing cell determinant of `ρ`. -/
theorem mem_closure_cellSet_dir {k : ℕ} [NeZero k] {Y : Finset (Fin 3 → ℝ)}
    {y : ZMod k → Fin 3 → ℝ} {ρ d : Fin 3 → ℝ}
    (h : ∀ i : ZMod k, ∀ v ∈ Y, v ≠ y i → v ≠ y (i + 1) →
      0 < (Matrix.of ![y (i + 1) - y i, v - y i, ρ]).det ∨
      ((Matrix.of ![y (i + 1) - y i, v - y i, ρ]).det = 0 ∧
        0 < (Matrix.of ![y (i + 1) - y i, v - y i, d]).det)) :
    (∃ q₀, q₀ ∈ cellSet Y y) ∧ ρ ∈ closure (cellSet Y y) := by
  have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ρ + ε • d ∈ cellSet Y y := by
    have hfin : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i : ZMod k, ∀ v ∈ Y,
        v ≠ y i → v ≠ y (i + 1) → 0 < (Matrix.of ![y (i + 1) - y i, v - y i, ρ + ε • d]).det := by
      rw [Filter.eventually_all]; intro i
      rw [Filter.eventually_all_finset]; intro v hv
      by_cases h1 : v ≠ y i ∧ v ≠ y (i + 1)
      · rcases h i v hv h1.1 h1.2 with hp | ⟨hz, hd⟩
        · have hcont : Continuous fun ε : ℝ =>
              (Matrix.of ![y (i + 1) - y i, v - y i, ρ + ε • d]).det := by
            simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            fun_prop
          have hlt : ∀ᶠ ε : ℝ in 𝓝 0, 0 < (Matrix.of ![y (i + 1) - y i, v - y i, ρ + ε • d]).det :=
            hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hp))
          have := Filter.Eventually.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))) hlt
          filter_upwards [this] with ε hε _ _ using hε
        · filter_upwards [self_mem_nhdsWithin] with ε hε _ _
          rw [det3_add_smul, hz, zero_add]; exact mul_pos hε hd
      · exact Filter.Eventually.of_forall fun ε a b => absurd ⟨a, b⟩ h1
    filter_upwards [hfin] with ε hε i v hv hvi hvi1 using hε i v hv hvi hvi1
  obtain ⟨ε, hq⟩ := hev.exists
  refine ⟨⟨_, hq⟩, Minimality.CornerEQ.mem_closure_cellSet hq fun i v hv h1 h2 => ?_⟩
  rcases h i v hv h1 h2 with hp | ⟨hz, _⟩
  · exact hp.le
  · exact hz.ge

set_option hygiene false in
macro "fprep" : tactic => `(tactic| (
  have h345 := H.h345
  have e3 := H.hx3
  obtain ⟨hY0, hY1, hY2, hY6, hx3, hs, ht, hst, p30, p31, p32, p40, p41, p42, p50, p51, p52, a1, a2, a6, b1, b2, b3, b5, c1, c3, c4, c6, d0, d1, d4, d5, e0, e1, e2, e5, f0, f1, f4, f6⟩ := H
  have e30 : Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) := by
    have := congrFun e3 0; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e31 : Y 3 1 = s * Y 4 1 + t * Y 5 1 := by
    have := congrFun e3 1; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  have e32 : Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
    have := congrFun e3 2; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hY0] at this; simp at this; linarith
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at p30 p31 p32 p40 p41 p42 p50 p51 p52 a1 a2 a6 b1 b2 b3 b5 c1 c3 c4 c6 d0 d1 d4 d5 e0 e1 e2 e5 f0 f1 f4 f6 h345 ⊢
  try simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at hx0
  try simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at hx1
  try simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, hY0, hY1, hY2, hY6] at hx2
  rw [e30] at hw0
  rw [e31] at hw1
  rw [e32] at hw2
  rw [e30, e31, e32] at *))

theorem zc4 : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
theorem zc5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
theorem fc7 : ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide

/-- all `Y i` distinct -/
theorem ne_all {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    ∀ i j : Fin 7, i ≠ j → Y i ≠ Y j := by
  intro i j hij h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have := H.p30; have := H.p31; have := H.p32; have := H.p40; have := H.p41; have := H.p42
  have := H.p50; have := H.p51; have := H.p52
  have hi := fc7 i
  have hj := fc7 j
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try exact hij rfl) <;>
    first
    | (simp [H.hY0, H.hY1, H.hY2, H.hY6] at h0 h1 h2; done)
    | (simp [H.hY0, H.hY1, H.hY2, H.hY6] at h0 h1 h2; linarith)
    | (have hh := H.d4; (first | rw [h] at hh | rw [← h] at hh); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hh; linarith)
    | (have hh := H.d5; (first | rw [h] at hh | rw [← h] at hh); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hh; linarith)
    | (have hh := H.a1; (first | rw [h] at hh); simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply] at hh; linarith)

theorem e1c_012 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 1 - Y 0, Y 2 - Y 0, Y 3 - Y 4]).det := by
  fprep; linarith only [hw2]

theorem e1c_013 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 1 - Y 0, Y 3 - Y 0, Y 3 - Y 4]).det := by
  fprep; linarith only [mul_pos a1 ht]

theorem e1c_014 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 1 - Y 0, Y 4 - Y 0, Y 3 - Y 4]).det := by
  fprep; linarith only [mul_pos a1 ht]

theorem e1c_015 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 1 - Y 0, Y 5 - Y 0, Y 3 - Y 4]).det := by
  fprep; linarith only [mul_pos (neg_pos.mpr c1) (sub_pos.mpr hw1), mul_pos p51 (sub_pos.mpr hw2)]

theorem e1c_016 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, Y 3 - Y 4]).det := by
  fprep; linarith only [hw1]

theorem e1c_160 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 6 - Y 1, Y 0 - Y 1, Y 3 - Y 4]).det := by
  fprep; linarith only [hw1]

theorem e1c_162 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 6 - Y 1, Y 2 - Y 1, Y 3 - Y 4]).det := by
  fprep; linarith only [hw0]

theorem e1c_163 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 6 - Y 1, Y 3 - Y 1, Y 3 - Y 4]).det := by
  fprep; linarith only [e1]

theorem e1c_164 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 6 - Y 1, Y 4 - Y 1, Y 3 - Y 4]).det := by
  fprep; linarith only [e1]

theorem e1c_165 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 6 - Y 1, Y 5 - Y 1, Y 3 - Y 4]).det := by
  fprep; linarith only [mul_pos p50 (sub_pos.mpr hw1), mul_pos p51 (sub_pos.mpr hw0)]

theorem e1c_640 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, Y 3 - Y 4]).det := by
  fprep; linarith only [b3]

theorem e1c_641 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 4 - Y 6, Y 1 - Y 6, Y 3 - Y 4]).det := by
  fprep; linarith only [e1]

theorem e1c_642 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 4 - Y 6, Y 2 - Y 6, Y 3 - Y 4]).det := by
  fprep; linarith only [d4]

theorem e1c_643 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    (Matrix.of ![Y 4 - Y 6, Y 3 - Y 6, Y 3 - Y 4]).det = 0 ∧ 0 < (Matrix.of ![Y 4 - Y 6, Y 3 - Y 6, Y 4 - Y 1]).det := by
  constructor <;> (fprep; linarith only [e1])

theorem e1c_645 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 4 - Y 6, Y 5 - Y 6, Y 3 - Y 4]).det := by
  fprep; linarith only [e5]

theorem e1c_401 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, Y 3 - Y 4]).det := by
  fprep; linarith only [mul_pos a1 ht]

theorem e1c_402 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 2 - Y 4, Y 3 - Y 4]).det := by
  fprep; linarith only [mul_pos a2 ht]

theorem e1c_403 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, Y 3 - Y 4]).det = 0 ∧ 0 < (Matrix.of ![Y 0 - Y 4, Y 3 - Y 4, Y 4 - Y 1]).det := by
  constructor <;> (fprep; linarith only [mul_pos a1 ht])

theorem e1c_405 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, Y 3 - Y 4]).det = 0 ∧ 0 < (Matrix.of ![Y 0 - Y 4, Y 5 - Y 4, Y 4 - Y 1]).det := by
  constructor <;> (fprep; linarith only [a1])

theorem e1c_406 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 < (Matrix.of ![Y 0 - Y 4, Y 6 - Y 4, Y 3 - Y 4]).det := by
  fprep; linarith only [b3]

theorem e1v_016 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 ≤ (Matrix.of ![Y 1 - Y 0, Y 6 - Y 0, Y 4 - Y 6]).det := by
  fprep; linarith only [p41]

theorem e1v_164 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 ≤ (Matrix.of ![Y 6 - Y 1, Y 4 - Y 1, Y 4 - Y 6]).det := by
  fprep; linarith only []

theorem e1v_640 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 ≤ (Matrix.of ![Y 4 - Y 6, Y 0 - Y 6, Y 4 - Y 6]).det := by
  fprep; linarith only []

theorem e1v_401 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0) (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    0 ≤ (Matrix.of ![Y 0 - Y 4, Y 1 - Y 4, Y 4 - Y 6]).det := by
  fprep; linarith only [p41]
def yE1 (Y : Fin 7 → Fin 3 → ℝ) : ZMod 4 → Fin 3 → ℝ := ![Y 0, Y 1, Y 6, Y 4]
theorem yE1_0 (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y 0 = Y 0 := rfl
theorem yE1_0p (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y (0 + 1) = Y 1 := rfl
theorem yE1_0q (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y (0 + 2) = Y 6 := rfl
theorem yE1_1 (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y 1 = Y 1 := rfl
theorem yE1_1p (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y (1 + 1) = Y 6 := rfl
theorem yE1_1q (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y (1 + 2) = Y 4 := rfl
theorem yE1_2 (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y 2 = Y 6 := rfl
theorem yE1_2p (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y (2 + 1) = Y 4 := rfl
theorem yE1_2q (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y (2 + 2) = Y 0 := rfl
theorem yE1_3 (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y 3 = Y 4 := rfl
theorem yE1_3p (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y (3 + 1) = Y 0 := rfl
theorem yE1_3q (Y : Fin 7 → Fin 3 → ℝ) : yE1 Y (3 + 2) = Y 1 := rfl

theorem e1_closure {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0)
    (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yE1 Y)) ∧
    (Y 3 - Y 4) ∈ closure (cellSet (Finset.univ.image Y) (yE1 Y)) := by
  refine mem_closure_cellSet_dir (d := Y 4 - Y 1) ?_
  intro i v hv hvi hvi1
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
  have hi := zc4 i
  have hj := fc7 j
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hvi; exact absurd rfl hvi
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hvi1; exact absurd rfl hvi1
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_012 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_013 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_014 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_015 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_016 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_160 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hvi; exact absurd rfl hvi
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_162 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_163 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_164 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_165 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hvi1; exact absurd rfl hvi1
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_640 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_641 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_642 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inr (e1c_643 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hvi1; exact absurd rfl hvi1
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_645 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hvi; exact absurd rfl hvi
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hvi1; exact absurd rfl hvi1
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_401 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_402 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inr (e1c_403 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hvi; exact absurd rfl hvi
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inr (e1c_405 H hw0 hw1 hw2)
  · simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact Or.inl (e1c_406 H hw0 hw1 hw2)

theorem e1_inj {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    Function.Injective (yE1 Y) := by
  have hne := ne_all H
  intro a b hab
  have ha := zc4 a
  have hb := zc4 b
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    first | rfl | (simp only [yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q] at hab; exact absurd hab (hne _ _ (by decide)))

theorem e1_mem {Y : Fin 7 → Fin 3 → ℝ} :
    ∀ i : ZMod 4, (yE1 Y) i ∈ Finset.univ.image Y := by
  intro i
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem Y (Finset.mem_univ _)

theorem e1_sigma {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0)
    (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2) :
    (Y 4 - Y 6) ∈ closure (convSet (yE1 Y)) := by
  obtain ⟨⟨q₀, hq₀⟩, _⟩ := e1_closure H hw0 hw1 hw2
  refine Minimality.CornerEQ.mem_closure_convSet
    (cellSet_subset_convSet (by norm_num) (e1_inj H) e1_mem hq₀) fun i => ?_
  have hi := zc4 i
  rcases hi with rfl | rfl | rfl | rfl
  · simp only [omega, yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact e1v_016 H hw0 hw1 hw2
  · simp only [omega, yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact e1v_164 H hw0 hw1 hw2
  · simp only [omega, yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact e1v_640 H hw0 hw1 hw2
  · simp only [omega, yE1_0, yE1_0p, yE1_0q, yE1_1, yE1_1p, yE1_1q, yE1_2, yE1_2p, yE1_2q, yE1_3, yE1_3p, yE1_3q]; exact e1v_401 H hw0 hw1 hw2

/-- `E1`: `0 ≤ <(Eᵀ E)(Y 4 - Y 6), Y 3 - Y 4>` under `¬ IsRupert`. -/
theorem e1_of_not_rupert {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hw0 : Y 3 0 < Y 4 0)
    (hw1 : Y 4 1 < Y 3 1) (hw2 : Y 3 2 < Y 4 2)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 4 - Y 6)) ⬝ᵥ (Y 3 - Y 4) := by
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE _
    (e1_inj H) (Finset.univ.image Y) e1_mem ((e1_closure H hw0 hw1 hw2).2) (e1_sigma H hw0 hw1 hw2) hlt)

end Minimality.TailRowsE
