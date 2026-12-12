module

public import Minimality.OffBandT2Cert

@[expose] public section

/-!
# s599: linear basis cells of the T2 certificate (Cramer multipliers)

A *linear* T2 certificate is a nonnegative row combination whose Gram coefficients satisfy
`m00, m11, m22 ≤ 0` (one `< 0`) and `m01, m02, m12 ≥ 0` (all three Theorem-D pairs on their linear
side).  At a vertex of that cone, `n + 1` rows `cols` are used and `n` coefficients `tight` vanish;
the multipliers are the signed maximal minors (`cofv`), and `cof_sum` (Laplace expansion of a matrix
with a repeated row) gives the vanishing for every shape, with no shape facts.

* `cof_sum` : generic Cramer identity.
* `LinCell`, `linCell_false` : any basis cell contradicts OB1 + PD (rows as in `t2_close`).
* `CellL`, `linCell_of_cellL` : the basis `(D4, M4, L2, L5, P4)`, tight `(m00, m11, m02, m12)`,
  sign `-1` (s599: 128 of the 363 T2 shapes, 17 of the 22 A291 residue shapes).
* `t2_certificate_lin` : `CellA5 ∨ CellA8 ∨ LinCell ∨ CertOK → False`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandT2Lin

open Minimality.OffBandDepths Minimality.OffBandT2Cert

variable {G : Matrix (Fin 3) (Fin 3) ℝ}

/-- Signed maximal minor (column `j` deleted) of an `n × (n+1)` array. -/
def cofv {n : ℕ} (e : Fin n → Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  (-1 : ℝ) ^ (j : ℕ) * (Matrix.of fun i c => e i (j.succAbove c)).det

/-- **Cramer identity**: the signed maximal minors are a kernel vector of every row. -/
theorem cof_sum {n : ℕ} (e : Fin n → Fin (n + 1) → ℝ) (t : Fin n) :
    ∑ j, cofv e j * e t j = 0 := by
  have h0 : (Matrix.of (Matrix.vecCons (e t) e)).det = 0 :=
    Matrix.det_zero_of_row_eq (i := 0) (j := t.succ) (Fin.succ_ne_zero t).symm
      (by ext c; simp)
  rw [Matrix.det_succ_row_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hs : (Matrix.of (Matrix.vecCons (e t) e)).submatrix Fin.succ j.succAbove =
      Matrix.of fun i c => e i (j.succAbove c) := by
    ext i c; simp
  rw [hs, cofv]
  simp only [Matrix.of_apply, Matrix.cons_val_zero]
  ring

/-- The tight-coefficient array of a basis: entry `(i, j)` = Gram coefficient `tight i` of row `cols j`. -/
def eC {n : ℕ} (x : Sh) (cols : Fin (n + 1) → Fin 8) (tight : Fin n → Fin 6) :
    Fin n → Fin (n + 1) → ℝ :=
  fun i j => cfG (t2S x (cols j)) (t2R x (cols j)) (tight i)

/-- Cramer multipliers of a basis, times a global sign `σ`. -/
def lamC {n : ℕ} (x : Sh) (cols : Fin (n + 1) → Fin 8) (tight : Fin n → Fin 6) (σ : ℝ) :
    Fin (n + 1) → ℝ :=
  fun j => σ * cofv (eC x cols tight) j

/-- Gram coefficients of the basis combination. -/
def mC {n : ℕ} (x : Sh) (cols : Fin (n + 1) → Fin 8) (tight : Fin n → Fin 6) (σ : ℝ) :
    Fin 6 → ℝ :=
  mOf (fun j => t2S x (cols j)) (fun j => t2R x (cols j)) (lamC x cols tight σ)

theorem mC_tight {n : ℕ} (x : Sh) (cols : Fin (n + 1) → Fin 8) (tight : Fin n → Fin 6) (σ : ℝ)
    (t : Fin n) : mC x cols tight σ (tight t) = 0 := by
  have h := cof_sum (eC x cols tight) t
  simp only [mC, mOf, lamC]
  rw [show (∑ j, σ * cofv (eC x cols tight) j * cfG (t2S x (cols j)) (t2R x (cols j)) (tight t))
      = σ * ∑ j, cofv (eC x cols tight) j * eC x cols tight t j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by simp only [eC]; ring), h,
    mul_zero]

/-- Linear side of Theorem D. -/
def LinOK (m : Fin 6 → ℝ) : Prop :=
  m 0 ≤ 0 ∧ m 1 ≤ 0 ∧ m 2 ≤ 0 ∧ (m 0 < 0 ∨ m 1 < 0 ∨ m 2 < 0) ∧ 0 ≤ m 3 ∧ 0 ≤ m 4 ∧ 0 ≤ m 5

theorem dualOK_of_linOK {m : Fin 6 → ℝ} (h : LinOK m) : ObDualOK m :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Or.inl h.2.2.2.2.1, Or.inl h.2.2.2.2.2.1, Or.inl h.2.2.2.2.2.2⟩

/-- A linear basis cell: label rows used only on their side of `Γ46`, Cramer multipliers `≥ 0`,
linear Theorem-D signs (automatic on the `tight` coefficients by `mC_tight`). -/
def LinCell {n : ℕ} (x : Sh) (cols : Fin (n + 1) → Fin 8) (tight : Fin n → Fin 6) (σ : ℝ) : Prop :=
  (∀ j, cols j = 5 → gam x ≤ 0) ∧ (∀ j, cols j = 6 → 0 < gam x) ∧
    (∀ j, 0 ≤ lamC x cols tight σ j) ∧ LinOK (mC x cols tight σ)

theorem linCell_false {n : ℕ} (x : Sh) (hs : ∀ i j, G i j = G j i) (h01 : G 0 1 ≤ 0)
    (h02 : G 0 2 ≤ 0) (h12 : G 1 2 ≤ 0) (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w)
    (hrow : ∀ i, i ≠ 5 → i ≠ 6 → 0 ≤ pr G (t2S x i) (t2R x i))
    (hL5 : gam x ≤ 0 → 0 ≤ pr G (t2S x 5) (t2R x 5))
    (hL8 : 0 < gam x → 0 ≤ pr G (t2S x 6) (t2R x 6))
    (cols : Fin (n + 1) → Fin 8) (tight : Fin n → Fin 6) (σ : ℝ)
    (h : LinCell x cols tight σ) : False := by
  obtain ⟨h5, h6, hl, hm⟩ := h
  refine close_of_dualOK hs h01 h02 h12 hpd (fun j => t2S x (cols j)) (fun j => t2R x (cols j))
    (lamC x cols tight σ) (fun j => mul_nonneg (hl j) ?_) (dualOK_of_linOK hm)
  show 0 ≤ pr G (t2S x (cols j)) (t2R x (cols j))
  by_cases c5 : cols j = 5
  · rw [c5]; exact hL5 (h5 j c5)
  by_cases c6 : cols j = 6
  · rw [c6]; exact hL8 (h6 j c6)
  exact hrow _ c5 c6

/-! ### The residue basis `(D4, M4, L2, L5, P4)`, tight `(m00, m11, m02, m12)` -/

/-- Rows `D4, M4, L2, L5, P4` (indices of `t2S` / `t2R`). -/
def colsL : Fin 5 → Fin 8 := ![2, 3, 4, 5, 7]

/-- Tight coefficients `m00, m11, m02, m12`. -/
def tightL : Fin 4 → Fin 6 := ![0, 1, 4, 5]

/-- **Cell L** (s599): `Γ46 ≤ 0`, the five Cramer multipliers (sign `-1`) are `≥ 0`, `m22 < 0`,
`m01 ≥ 0`.  Exact census: 128 of the 363 T2 shapes, all 17 linear A291-residue shapes. -/
def CellL (x : Sh) : Prop :=
  gam x ≤ 0 ∧ (∀ j, 0 ≤ lamC x colsL tightL (-1) j) ∧ mC x colsL tightL (-1) 2 < 0 ∧
    0 ≤ mC x colsL tightL (-1) 3

theorem linCell_of_cellL (x : Sh) (h : CellL x) : LinCell x colsL tightL (-1) := by
  obtain ⟨hg, hl, h2, h3⟩ := h
  have e0 : mC x colsL tightL (-1) 0 = 0 := mC_tight x colsL tightL (-1) 0
  have e1 : mC x colsL tightL (-1) 1 = 0 := mC_tight x colsL tightL (-1) 1
  have e4 : mC x colsL tightL (-1) 4 = 0 := mC_tight x colsL tightL (-1) 2
  have e5 : mC x colsL tightL (-1) 5 = 0 := mC_tight x colsL tightL (-1) 3
  refine ⟨fun _ _ => hg, fun j hj => ?_, hl, ?_⟩
  · fin_cases j <;> simp [colsL] at hj
  · exact ⟨e0.le, e1.le, h2.le, Or.inr (Or.inr h2), h3, e4.ge, e5.ge⟩

theorem cellL_false (x : Sh) (hs : ∀ i j, G i j = G j i) (h01 : G 0 1 ≤ 0)
    (h02 : G 0 2 ≤ 0) (h12 : G 1 2 ≤ 0) (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w)
    (hrow : ∀ i, i ≠ 5 → i ≠ 6 → 0 ≤ pr G (t2S x i) (t2R x i))
    (hL5 : gam x ≤ 0 → 0 ≤ pr G (t2S x 5) (t2R x 5))
    (hL8 : 0 < gam x → 0 ≤ pr G (t2S x 6) (t2R x 6)) (h : CellL x) : False :=
  linCell_false x hs h01 h02 h12 hpd hrow hL5 hL8 colsL tightL (-1) (linCell_of_cellL x h)

/-- **T2 certificate with linear basis cells.** -/
theorem t2_certificate_lin (x : Sh) (hx : T2F x) (hs : ∀ i j, G i j = G j i) (h01 : G 0 1 ≤ 0)
    (h02 : G 0 2 ≤ 0) (h12 : G 1 2 ≤ 0) (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w)
    (hrow : ∀ i, i ≠ 5 → i ≠ 6 → 0 ≤ pr G (t2S x i) (t2R x i))
    (hL5 : gam x ≤ 0 → 0 ≤ pr G (t2S x 5) (t2R x 5))
    (hL8 : 0 < gam x → 0 ≤ pr G (t2S x 6) (t2R x 6))
    (hcell : CellA5 x ∨ CellA8 x ∨
      (∃ (n : ℕ) (cols : Fin (n + 1) → Fin 8) (tight : Fin n → Fin 6) (σ : ℝ),
        LinCell x cols tight σ) ∨ ∃ lam, CertOK x lam) : False := by
  rcases hcell with h | h | ⟨n, cols, tight, σ, h⟩ | h
  · exact t2_certificate x hx hs h01 h02 h12 hpd hrow hL5 hL8 (Or.inl h)
  · exact t2_certificate x hx hs h01 h02 h12 hpd hrow hL5 hL8 (Or.inr (Or.inl h))
  · exact linCell_false x hs h01 h02 h12 hpd hrow hL5 hL8 cols tight σ h
  · exact t2_certificate x hx hs h01 h02 h12 hpd hrow hL5 hL8 (Or.inr (Or.inr h))

/-- The witness shape. -/
noncomputable def wCellL : Sh := ⟨1/10, 3/2, 3, 4/5, 1/5, 7/5, 1/2, 13/10, 1/2⟩

theorem wl0 : 0 ≤ lamC wCellL colsL tightL (-1) 0 := by
  unfold lamC cofv; rw [Matrix.det_succ_row_zero]; simp only [Fin.sum_univ_succ]
  norm_num [eC, colsL, tightL, wCellL, cfG, t2S, t2R, Matrix.det_fin_three, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val]

theorem wl1 : 0 ≤ lamC wCellL colsL tightL (-1) 1 := by
  unfold lamC cofv; rw [Matrix.det_succ_row_zero]; simp only [Fin.sum_univ_succ]
  norm_num [eC, colsL, tightL, wCellL, cfG, t2S, t2R, Matrix.det_fin_three, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val]

theorem wl2 : 0 ≤ lamC wCellL colsL tightL (-1) 2 := by
  unfold lamC cofv; rw [Matrix.det_succ_row_zero]; simp only [Fin.sum_univ_succ]
  norm_num [eC, colsL, tightL, wCellL, cfG, t2S, t2R, Matrix.det_fin_three, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val]

theorem wl3 : 0 ≤ lamC wCellL colsL tightL (-1) 3 := by
  unfold lamC cofv; rw [Matrix.det_succ_row_zero]; simp only [Fin.sum_univ_succ]
  norm_num [eC, colsL, tightL, wCellL, cfG, t2S, t2R, Matrix.det_fin_three, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val]

theorem wl4 : 0 ≤ lamC wCellL colsL tightL (-1) 4 := by
  unfold lamC cofv; rw [Matrix.det_succ_row_zero]; simp only [Fin.sum_univ_succ]
  norm_num [eC, colsL, tightL, wCellL, cfG, t2S, t2R, Matrix.det_fin_three, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val]

theorem wm2 : mC wCellL colsL tightL (-1) 2 < 0 := by
  unfold mC mOf lamC cofv; simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero]
  norm_num [eC, colsL, tightL, wCellL, cfG, t2S, t2R, Matrix.det_fin_three, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val]

theorem wm3 : 0 ≤ mC wCellL colsL tightL (-1) 3 := by
  unfold mC mOf lamC cofv; simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero]
  norm_num [eC, colsL, tightL, wCellL, cfG, t2S, t2R, Matrix.det_fin_three, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val]

/-- Non-vacuity of `CellL` (exact; the C++ census `c599e` finds the same point). -/
theorem cellL_witness : CellL wCellL := by
  refine ⟨by norm_num [gam, wCellL], fun j => ?_, wm2, wm3⟩
  fin_cases j
  exacts [wl0, wl1, wl2, wl3, wl4]

end Minimality.OffBandT2Lin
