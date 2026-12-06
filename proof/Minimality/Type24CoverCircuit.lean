module

public import Minimality.Type24CoverCell
public import Minimality.Type24CoverDual

/-!
# Type24CoverCircuit

Generic circuit-form certificate infrastructure for shape-uniform OB1 cells (`OB1-CELL-CONSULT-FABLE.md`):
1. Polyhedral dual `Z*` (`PolyDualStrict`, `PolyDualClosed`) and `Z*` + rank-one PSD terms
   `N + ∑ k, c_k • symOuter (v_k) (v_k)` (`c_k ≥ 0`), proving `DualOK` / `0 < pairG G S` on
   `OB1Cone \ {0}` and `0 ≤ pairG G S` on `OB1Cone`.
2. Universal determinant / Laplace identity for general `n`:
   `∑ i : Fin (n + 1), ((-1 : ℝ) ^ (i : ℕ) * (Matrix.of (v ∘ i.succAbove)).det) • v i = 0`.
3. Orthant forms without existential multipliers:
   * `two_row` (multiplier form) and `two_row_sign_literals` (explicit `lam` from `2×2` coordinate
     minor sign conditions, no existential multiplier).
   * `circuit_orthant` and `circuit_orthant_of_det` (general `k`-row circuit in `ℝ⁶` via the
     universal `6×6` minor identity + `Z*` generators), and `three_row_of_det` as a corollary.
4. Explicit rational satisfiability of `two_row_sign_literals` on a non-trivial pair `(C0, M0)`
   where neither row alone lies in `Z*`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.CoverOB1.Circuit

open Finset Minimality.CoverOB1 Minimality.CoverCell

/-! ### 1. Polyhedral dual `Z*` and rank-one PSD extensions -/

/-- Strict polyhedral dual `Z*`: symmetric, `S a a > 0` on the diagonal, `S a b ≤ 0` off-diagonal. -/
def PolyDualStrict (S : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ a b, S a b = S b a) ∧ (∀ a, 0 < S a a) ∧ (∀ a b, a ≠ b → S a b ≤ 0)

/-- Closed polyhedral dual `Z*`: symmetric, `S a a ≥ 0` on the diagonal, `S a b ≤ 0` off-diagonal. -/
def PolyDualClosed (S : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ a b, S a b = S b a) ∧ (∀ a, 0 ≤ S a a) ∧ (∀ a b, a ≠ b → S a b ≤ 0)

private theorem ob1_diag_nonneg {G : Fin 3 → Fin 3 → ℝ} (hG : OB1Cone G) (a : Fin 3) :
    0 ≤ G a a := by
  have hpsd := hG.2.1 (fun i => if i = a then 1 else 0)
  simpa [Fin.sum_univ_three] using hpsd

private theorem ob1_diag_pos_of_ne_zero {G : Fin 3 → Fin 3 → ℝ} (hG : OB1Cone G) (hne : G ≠ 0) :
    ∃ a : Fin 3, 0 < G a a := by
  by_contra h
  push Not at h
  have hdiag : ∀ a, G a a = 0 := fun a => le_antisymm (h a) (ob1_diag_nonneg hG a)
  have hoff : ∀ a b, a ≠ b → G a b = 0 := by
    intro a b hab
    have hle : G a b ≤ 0 := hG.2.2 a b hab
    have hp := hG.2.1 (fun i => if i = a then 1 else if i = b then 1 else 0)
    have hsym10 : G 1 0 = G 0 1 := hG.1 1 0
    have hsym20 : G 2 0 = G 0 2 := hG.1 2 0
    have hsym21 : G 2 1 = G 1 2 := hG.1 2 1
    fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab) <;>
      (dsimp at hle ⊢; simp [Fin.sum_univ_three, hdiag 0, hdiag 1, hdiag 2, hsym10, hsym20, hsym21] at hp; linarith)
  apply hne
  ext a b
  by_cases hab : a = b
  · subst hab; exact hdiag a
  · exact hoff a b hab

theorem polyDualClosed_pairG_nonneg {S G : Fin 3 → Fin 3 → ℝ}
    (hS : PolyDualClosed S) (hG : OB1Cone G) : 0 ≤ pairG G S := by
  unfold pairG
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    exact mul_nonneg (ob1_diag_nonneg hG a) (hS.2.1 a)
  · exact mul_nonneg_of_nonpos_of_nonpos (hG.2.2 a b hab) (hS.2.2 a b hab)

theorem polyDualStrict_pairG_pos {S G : Fin 3 → Fin 3 → ℝ}
    (hS : PolyDualStrict S) (hG : OB1Cone G) (hne : G ≠ 0) : 0 < pairG G S := by
  obtain ⟨a0, ha0⟩ := ob1_diag_pos_of_ne_zero hG hne
  have hterm : ∀ a b : Fin 3, 0 ≤ G a b * S a b := fun a b => by
    by_cases hab : a = b
    · subst hab; exact mul_nonneg (ob1_diag_nonneg hG a) (hS.2.1 a).le
    · exact mul_nonneg_of_nonpos_of_nonpos (hG.2.2 a b hab) (hS.2.2 a b hab)
  have h0 : 0 < G a0 a0 * S a0 a0 := mul_pos ha0 (hS.2.1 a0)
  have hsum_a0 : 0 < ∑ b : Fin 3, G a0 b * S a0 b :=
    Finset.sum_pos' (fun b _ => hterm a0 b) ⟨a0, Finset.mem_univ a0, h0⟩
  exact Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => hterm a b)
    ⟨a0, Finset.mem_univ a0, hsum_a0⟩

theorem polyDualStrict_dualOK {S : Fin 3 → Fin 3 → ℝ} (hS : PolyDualStrict S) : DualOK S :=
  dualOK_of_symm_pairG_pos S hS.1 fun _G hG hne => polyDualStrict_pairG_pos hS hG hne

theorem pairG_symOuter_self_nonneg {G : Fin 3 → Fin 3 → ℝ} (hG : OB1Cone G) (v : Fin 3 → ℝ) :
    0 ≤ pairG G (Minimality.CoverCell.symOuter v v) := by
  rw [Minimality.CoverCell.pairG_symOuter G hG.1 v v]
  have h : pairG G (Minimality.CoverOB1.outerM v v) = ∑ a, ∑ b, v a * G a b * v b := by
    simp only [pairG, Minimality.CoverOB1.outerM, Fin.sum_univ_three]
    ring
  rw [h]
  exact hG.2.1 v

private theorem pairG_add_rankOne {m : ℕ} (G N : Fin 3 → Fin 3 → ℝ) (c : Fin m → ℝ)
    (v : Fin m → Fin 3 → ℝ) :
    pairG G (fun a b => N a b + ∑ k, c k * Minimality.CoverCell.symOuter (v k) (v k) a b) =
      pairG G N + ∑ k, c k * pairG G (Minimality.CoverCell.symOuter (v k) (v k)) := by
  simp only [pairG, mul_add, Finset.sum_add_distrib]
  refine congr_arg₂ (· + ·) rfl ?_
  calc ∑ a : Fin 3, ∑ b : Fin 3, G a b * ∑ k : Fin m, c k * Minimality.CoverCell.symOuter (v k) (v k) a b
      = ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin m, G a b * (c k * Minimality.CoverCell.symOuter (v k) (v k) a b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.mul_sum ..
    _ = ∑ a : Fin 3, ∑ k : Fin m, ∑ b : Fin 3, G a b * (c k * Minimality.CoverCell.symOuter (v k) (v k) a b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ k : Fin m, ∑ a : Fin 3, ∑ b : Fin 3, G a b * (c k * Minimality.CoverCell.symOuter (v k) (v k) a b) :=
        Finset.sum_comm
    _ = ∑ k : Fin m, c k * ∑ a : Fin 3, ∑ b : Fin 3, G a b * Minimality.CoverCell.symOuter (v k) (v k) a b := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring

/-- `S = N + ∑ k, c k • symOuter (v k) (v k)` with `c k ≥ 0` and `N ∈ PolyDualClosed` has
`0 ≤ pairG G S` for all `G ∈ OB1Cone` (and hence `DualOKNonStrict S`). -/
theorem polyDualClosed_add_rankOne_pairG_nonneg {m : ℕ} (N : Fin 3 → Fin 3 → ℝ)
    (c : Fin m → ℝ) (v : Fin m → Fin 3 → ℝ)
    (hN : PolyDualClosed N) (hc : ∀ k, 0 ≤ c k) {G : Fin 3 → Fin 3 → ℝ} (hG : OB1Cone G) :
    0 ≤ pairG G (fun a b => N a b + ∑ k, c k * Minimality.CoverCell.symOuter (v k) (v k) a b) := by
  rw [pairG_add_rankOne]
  refine add_nonneg (polyDualClosed_pairG_nonneg hN hG) ?_
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (pairG_symOuter_self_nonneg hG (v k))

/-- `S = N + ∑ k, c k • symOuter (v k) (v k)` with `c k ≥ 0` and `N ∈ PolyDualStrict` satisfies
`0 < pairG G S` on `OB1Cone \ {0}` and hence `DualOK S`. -/
theorem polyDualStrict_add_rankOne_pairG_pos {m : ℕ} (N : Fin 3 → Fin 3 → ℝ)
    (c : Fin m → ℝ) (v : Fin m → Fin 3 → ℝ)
    (hN : PolyDualStrict N) (hc : ∀ k, 0 ≤ c k)
    {G : Fin 3 → Fin 3 → ℝ} (hG : OB1Cone G) (hne : G ≠ 0) :
    0 < pairG G (fun a b => N a b + ∑ k, c k * Minimality.CoverCell.symOuter (v k) (v k) a b) := by
  rw [pairG_add_rankOne]
  refine add_pos_of_pos_of_nonneg (polyDualStrict_pairG_pos hN hG hne) ?_
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (pairG_symOuter_self_nonneg hG (v k))

theorem polyDualStrict_add_rankOne_dualOK {m : ℕ} (N : Fin 3 → Fin 3 → ℝ)
    (c : Fin m → ℝ) (v : Fin m → Fin 3 → ℝ)
    (hN : PolyDualStrict N) (hc : ∀ k, 0 ≤ c k) :
    DualOK (fun a b => N a b + ∑ k, c k * Minimality.CoverCell.symOuter (v k) (v k) a b) := by
  refine dualOK_of_symm_pairG_pos _ ?_ fun G hG hne =>
    polyDualStrict_add_rankOne_pairG_pos N c v hN hc hG hne
  intro a b
  simp only [hN.1 a b]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Minimality.CoverCell.symOuter, mul_comm]

/-! ### 2. Universal determinant / Laplace identity -/

/-- Universal determinant identity for `n + 1` vectors in `ℝⁿ`:
`∑ i, (-1)^i * det(v with row i omitted) • v i = 0`. -/
theorem universal_det_identity {n : ℕ} (v : Fin (n + 1) → (Fin n → ℝ)) :
    ∑ i : Fin (n + 1), ((-1 : ℝ) ^ (i : ℕ) * (Matrix.of (v ∘ i.succAbove)).det) • v i = 0 := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun k c => Fin.cases (v k j) (fun c' => v k c') c
  have hdet0 : M.det = 0 := by
    apply Matrix.det_zero_of_column_eq (i := 0) (j := j.succ) (Fin.succ_ne_zero j).symm
    intro k
    simp [M]
  have hdet_exp := Matrix.det_succ_column_zero M
  rw [hdet0] at hdet_exp
  have hsub : ∀ i : Fin (n + 1),
      (M.submatrix i.succAbove Fin.succ).det = (Matrix.of (v ∘ i.succAbove)).det := fun _ => rfl
  have hcol0 : ∀ i : Fin (n + 1), M i 0 = v i j := fun _ => rfl
  simp_rw [hsub, hcol0] at hdet_exp
  calc ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * (Matrix.of (v ∘ i.succAbove)).det * v i j
      = ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * v i j * (Matrix.of (v ∘ i.succAbove)).det :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := hdet_exp.symm

/-! ### 3. Orthant forms without existential multipliers -/

/-- The 6-dimensional coordinate embedding of a symmetric `3×3` matrix into the `Z*`-nonnegative
orthant: `(S 0 0, S 1 1, S 2 2, -S 0 1, -S 0 2, -S 1 2)`.
`S` lies in `PolyDualStrict` iff `symCoords S` has `> 0` on `0..2` and `≥ 0` on `3..5`. -/
def symCoords (S : Fin 3 → Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![S 0 0, S 1 1, S 2 2, -S 0 1, -S 0 2, -S 1 2]

theorem polyDualStrict_of_symCoords {S : Fin 3 → Fin 3 → ℝ} (hsym : ∀ a b, S a b = S b a)
    (hdiag : ∀ i : Fin 3, 0 < symCoords S ⟨i.val, by omega⟩)
    (hoff : ∀ i : Fin 3, 0 ≤ symCoords S ⟨i.val + 3, by omega⟩) :
    PolyDualStrict S := by
  refine ⟨hsym, fun a => ?_, fun a b hab => ?_⟩
  · fin_cases a
    · exact hdiag 0
    · exact hdiag 1
    · exact hdiag 2
  · fin_cases a <;> fin_cases b <;> dsimp
    · simp at hab
    · have := hoff 0; simp [symCoords] at this; linarith
    · have := hoff 1; simp [symCoords] at this; linarith
    · have := hoff 0; simp [symCoords] at this; rw [hsym 1 0]; linarith
    · simp at hab
    · have := hoff 2; simp [symCoords] at this; linarith
    · have := hoff 1; simp [symCoords] at this; rw [hsym 2 0]; linarith
    · have := hoff 2; simp [symCoords] at this; rw [hsym 2 1]; linarith
    · simp at hab

/-- Multiplier form of `two_row`: if `lam > 0` and `lam • C + M ∈ PolyDualStrict`, then for every
nonzero `G ∈ OB1Cone`, either `0 < pairG G C` or `0 < pairG G M`. -/
theorem two_row {C M : Fin 3 → Fin 3 → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hZ : PolyDualStrict (fun a b => lam * C a b + M a b))
    {G : Fin 3 → Fin 3 → ℝ} (hG : OB1Cone G) (hne : G ≠ 0) :
    0 < pairG G C ∨ 0 < pairG G M := by
  have hpos := polyDualStrict_pairG_pos hZ hG hne
  have hsplit : pairG G (fun a b => lam * C a b + M a b) = lam * pairG G C + pairG G M := by
    simp only [pairG, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    refine congr_arg₂ (· + ·) ?_ rfl
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hsplit] at hpos
  by_contra h
  push Not at h
  nlinarith

/-- Sign-literal form of `two_row` (no existential multiplier `lam`):
given two pivot coordinates `p, q : Fin 6` with `C_p > 0`, `C_q < 0`, `M_p < 0`, `M_q > 0`,
explicit `lam := -(M_p * C_q + M_q * C_p) / (2 * C_p * C_q)` (midpoint of `-M_p/C_p` and `-M_q/C_q`),
and the `2×2` coordinate minor conditions `C_i * M_j - M_i * C_j` on every coordinate `i : Fin 6`,
we obtain `0 < pairG G C ∨ 0 < pairG G M` for every nonzero `G ∈ OB1Cone`. -/
theorem two_row_sign_literals {C M : Fin 3 → Fin 3 → ℝ}
    (hCsym : ∀ a b, C a b = C b a) (hMsym : ∀ a b, M a b = M b a)
    (p q : Fin 6)
    (hCp : 0 < symCoords C p) (hCq : symCoords C q < 0)
    (hMp : symCoords M p < 0) (hMq : 0 < symCoords M q)
    (hpq : 0 < symCoords C p * symCoords M q - symCoords M p * symCoords C q)
    (hdiag : ∀ i : Fin 3, let idx : Fin 6 := ⟨i.val, by omega⟩
      (0 < symCoords C idx → 0 ≤ symCoords M idx * symCoords C p - symCoords C idx * symCoords M p) ∧
      (symCoords C idx < 0 → 0 ≤ symCoords C idx * symCoords M q - symCoords M idx * symCoords C q) ∧
      (symCoords C idx = 0 → 0 < symCoords M idx))
    (hoff : ∀ i : Fin 3, let idx : Fin 6 := ⟨i.val + 3, by omega⟩
      (0 < symCoords C idx → 0 ≤ symCoords M idx * symCoords C p - symCoords C idx * symCoords M p) ∧
      (symCoords C idx < 0 → 0 ≤ symCoords C idx * symCoords M q - symCoords M idx * symCoords C q) ∧
      (symCoords C idx = 0 → 0 ≤ symCoords M idx))
    {G : Fin 3 → Fin 3 → ℝ} (hG : OB1Cone G) (hne : G ≠ 0) :
    0 < pairG G C ∨ 0 < pairG G M := by
  let cp := symCoords C p
  let cq := symCoords C q
  let mp := symCoords M p
  let mq := symCoords M q
  let lam : ℝ := -(mp * cq + mq * cp) / (2 * cp * cq)
  have hcp0 : cp ≠ 0 := hCp.ne'
  have hcq0 : cq ≠ 0 := hCq.ne
  have h2cpcq : 2 * cp * cq < 0 := by nlinarith
  have hnum_neg : mp * cq + mq * cp > 0 := by
    have h1 : 0 < (-mp) * (-cq) := mul_pos (neg_pos.mpr hMp) (neg_pos.mpr hCq)
    have h2 : 0 < mq * cp := mul_pos hMq hCp
    nlinarith
  have hlam : 0 < lam := div_pos_of_neg_of_neg (neg_lt_zero.mpr hnum_neg) h2cpcq
  have hlow : -mp / cp < lam := by
    have hdiff : lam - (-mp / cp) = -(cp * mq - mp * cq) / (2 * cp * cq) := by
      dsimp only [lam]; field_simp [hcp0, hcq0]; ring
    rw [← sub_pos, hdiff]
    exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hpq) h2cpcq
  have hhigh : lam < -mq / cq := by
    have hdiff : (-mq / cq) - lam = -(cp * mq - mp * cq) / (2 * cp * cq) := by
      dsimp only [lam]; field_simp [hcp0, hcq0]; ring
    rw [← sub_pos, hdiff]
    exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hpq) h2cpcq
  have hSsym : ∀ a b, lam * C a b + M a b = lam * C b a + M b a := fun a b => by
    rw [hCsym a b, hMsym a b]
  have hScoord : ∀ idx : Fin 6, symCoords (fun a b => lam * C a b + M a b) idx =
      lam * symCoords C idx + symCoords M idx := fun idx => by
    fin_cases idx <;> simp [symCoords] <;> ring
  have hZ : PolyDualStrict (fun a b => lam * C a b + M a b) := by
    apply polyDualStrict_of_symCoords hSsym
    · intro i
      rw [hScoord]
      rcases hdiag i with ⟨hpos, hneg, hzer⟩
      set idx : Fin 6 := ⟨i.val, by omega⟩
      rcases lt_trichotomy (symCoords C idx) 0 with hlt | heq | hgt
      · have hminor := hneg hlt
        have hlam_lt : lam < -symCoords M idx / symCoords C idx :=
          lt_of_lt_of_le hhigh (by
            have : (-symCoords M idx / symCoords C idx) - (-mq / cq) =
                (symCoords C idx * mq - symCoords M idx * cq) / (symCoords C idx * cq) := by
              field_simp [hlt.ne, hcq0]; ring
            have hden : 0 < symCoords C idx * cq := mul_pos_of_neg_of_neg hlt hCq
            have : 0 ≤ (symCoords C idx * mq - symCoords M idx * cq) / (symCoords C idx * cq) :=
              div_nonneg hminor hden.le
            linarith)
        have : symCoords C idx * lam + symCoords M idx > 0 := by
          have := mul_lt_mul_of_neg_left hlam_lt hlt
          have hmul : symCoords C idx * (-symCoords M idx / symCoords C idx) = -symCoords M idx := by
            field_simp [hlt.ne]
          linarith
        linarith
      · rw [heq, mul_zero, zero_add]; exact hzer heq
      · have hminor := hpos hgt
        have hlam_gt : -symCoords M idx / symCoords C idx < lam :=
          lt_of_le_of_lt (by
            have : (-mp / cp) - (-symCoords M idx / symCoords C idx) =
                (symCoords M idx * cp - symCoords C idx * mp) / (symCoords C idx * cp) := by
              field_simp [hgt.ne', hcp0]; ring
            have hden : 0 < symCoords C idx * cp := mul_pos hgt hCp
            have : 0 ≤ (symCoords M idx * cp - symCoords C idx * mp) / (symCoords C idx * cp) :=
              div_nonneg hminor hden.le
            linarith) hlow
        have := mul_lt_mul_of_pos_left hlam_gt hgt
        have hmul : symCoords C idx * (-symCoords M idx / symCoords C idx) = -symCoords M idx := by
          field_simp [hgt.ne']
        linarith
    · intro i
      rw [hScoord]
      rcases hoff i with ⟨hpos, hneg, hzer⟩
      set idx : Fin 6 := ⟨i.val + 3, by omega⟩
      rcases lt_trichotomy (symCoords C idx) 0 with hlt | heq | hgt
      · have hminor := hneg hlt
        have hlam_le : lam ≤ -symCoords M idx / symCoords C idx :=
          le_trans hhigh.le (by
            have : (-symCoords M idx / symCoords C idx) - (-mq / cq) =
                (symCoords C idx * mq - symCoords M idx * cq) / (symCoords C idx * cq) := by
              field_simp [hlt.ne, hcq0]; ring
            have hden : 0 < symCoords C idx * cq := mul_pos_of_neg_of_neg hlt hCq
            have : 0 ≤ (symCoords C idx * mq - symCoords M idx * cq) / (symCoords C idx * cq) :=
              div_nonneg hminor hden.le
            linarith)
        have := mul_le_mul_of_nonpos_left hlam_le hlt.le
        have hmul : symCoords C idx * (-symCoords M idx / symCoords C idx) = -symCoords M idx := by
          field_simp [hlt.ne]
        linarith
      · rw [heq, mul_zero, zero_add]; exact hzer heq
      · have hminor := hpos hgt
        have hlam_ge : -symCoords M idx / symCoords C idx ≤ lam :=
          le_trans (by
            have : (-mp / cp) - (-symCoords M idx / symCoords C idx) =
                (symCoords M idx * cp - symCoords C idx * mp) / (symCoords C idx * cp) := by
              field_simp [hgt.ne', hcp0]; ring
            have hden : 0 < symCoords C idx * cp := mul_pos hgt hCp
            have : 0 ≤ (symCoords M idx * cp - symCoords C idx * mp) / (symCoords C idx * cp) :=
              div_nonneg hminor hden.le
            linarith) hlow.le
        have := mul_le_mul_of_nonneg_left hlam_ge hgt.le
        have hmul : symCoords C idx * (-symCoords M idx / symCoords C idx) = -symCoords M idx := by
          field_simp [hgt.ne']
        linarith
  exact two_row hlam hZ hG hne

/-- General `k`-row circuit orthant lemma: if nonnegative linear combination `∑ i, α i • R i`
equals a symmetric matrix `S` with `0 < pairG G S` on `OB1Cone \ {0}` (e.g. `S ∈ PolyDualStrict`),
then for every nonzero `G ∈ OB1Cone`, some row `R i` has `0 < pairG G (R i)`. -/
theorem circuit_orthant {k : ℕ} (R : Fin k → Fin 3 → Fin 3 → ℝ) (α : Fin k → ℝ)
    (hα : ∀ i, 0 ≤ α i) (S : Fin 3 → Fin 3 → ℝ)
    (hcomb : ∀ a b, ∑ i : Fin k, α i * R i a b = S a b)
    (hS : ∀ G, OB1Cone G → G ≠ 0 → 0 < pairG G S)
    {G : Fin 3 → Fin 3 → ℝ} (hG : OB1Cone G) (hne : G ≠ 0) :
    ∃ i : Fin k, 0 < pairG G (R i) := by
  have hpos := hS G hG hne
  have hsplit : pairG G S = ∑ i : Fin k, α i * pairG G (R i) := by
    simp only [pairG]
    conv_lhs => simp only [← hcomb, Finset.mul_sum]
    calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin k, G a b * (α i * R i a b)
        = ∑ a : Fin 3, ∑ i : Fin k, ∑ b : Fin 3, G a b * (α i * R i a b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ i : Fin k, ∑ a : Fin 3, ∑ b : Fin 3, G a b * (α i * R i a b) := Finset.sum_comm
      _ = ∑ i : Fin k, α i * ∑ a : Fin 3, ∑ b : Fin 3, G a b * R i a b := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_; ring
  rw [hsplit] at hpos
  by_contra h
  push Not at h
  have hle : ∑ i : Fin k, α i * pairG G (R i) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hα i) (h i)
  linarith

/-- Determinant-circuit orthant lemma in `ℝ⁶`: given `k ≤ 7` symmetric rows `V 0 .. V (k-1)` and
`7 - k` symmetric `Z*`-side generators `V k .. V 6`, let `d i := (-1)^i * det(V_{-i})` in `symCoords`.
If `d i ≥ 0` for `i < k`, `d j ≤ 0` for `j ≥ k`, and `-∑ j ≥ k, d j • V j` lies in `PolyDualStrict`
(so `∑ i < k, d i • V i = -∑ j ≥ k, d j • V j`), then every nonzero `G ∈ OB1Cone` has
`0 < pairG G (V i)` for some `i < k`. -/
theorem circuit_orthant_of_det {k : ℕ} (hk : k ≤ 7)
    (V : Fin 7 → Fin 3 → Fin 3 → ℝ) (hV : ∀ i a b, V i a b = V i b a)
    (hrow : ∀ i : Fin 7, i.val < k →
      0 ≤ (-1 : ℝ) ^ (i : ℕ) * (Matrix.of ((fun r => symCoords (V r)) ∘ i.succAbove)).det)
    (hgen : PolyDualStrict (fun a b =>
      ∑ j : Fin 7, if k ≤ j.val then
        -((-1 : ℝ) ^ (j : ℕ) * (Matrix.of ((fun r => symCoords (V r)) ∘ j.succAbove)).det) * V j a b
      else 0))
    {G : Fin 3 → Fin 3 → ℝ} (hG : OB1Cone G) (hne : G ≠ 0) :
    ∃ i : Fin k, 0 < pairG G (V ⟨i.val, lt_of_lt_of_le i.2 hk⟩) := by
  let d : Fin 7 → ℝ := fun i =>
    (-1 : ℝ) ^ (i : ℕ) * (Matrix.of ((fun r => symCoords (V r)) ∘ i.succAbove)).det
  have hid := universal_det_identity (fun r => symCoords (V r))
  have hcoord : ∀ c : Fin 6, ∑ i : Fin 7, d i * symCoords (V i) c = 0 := fun c => by
    have := congr_fun hid c
    simpa [d, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hmat : ∀ a b : Fin 3, ∑ i : Fin 7, d i * V i a b = 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> dsimp
    · simpa [symCoords] using hcoord 0
    · have := hcoord 3; simp [symCoords] at this; linarith
    · have := hcoord 4; simp [symCoords] at this; linarith
    · have := hcoord 3; simp [symCoords] at this
      have h10 : ∑ i : Fin 7, d i * V i 1 0 = ∑ i : Fin 7, d i * V i 0 1 := by simp_rw [hV _ 1 0]
      linarith
    · simpa [symCoords] using hcoord 1
    · have := hcoord 5; simp [symCoords] at this; linarith
    · have := hcoord 4; simp [symCoords] at this
      have h20 : ∑ i : Fin 7, d i * V i 2 0 = ∑ i : Fin 7, d i * V i 0 2 := by simp_rw [hV _ 2 0]
      linarith
    · have := hcoord 5; simp [symCoords] at this
      have h21 : ∑ i : Fin 7, d i * V i 2 1 = ∑ i : Fin 7, d i * V i 1 2 := by simp_rw [hV _ 2 1]
      linarith
    · simpa [symCoords] using hcoord 2
  let R : Fin k → Fin 3 → Fin 3 → ℝ := fun i => V ⟨i.val, lt_of_lt_of_le i.2 hk⟩
  let α : Fin k → ℝ := fun i => d ⟨i.val, lt_of_lt_of_le i.2 hk⟩
  let S : Fin 3 → Fin 3 → ℝ := fun a b =>
    ∑ j : Fin 7, if k ≤ j.val then -d j * V j a b else 0
  have hcomb : ∀ a b, ∑ i : Fin k, α i * R i a b = S a b := by
    intro a b
    have h7 : ∑ i : Fin 7, d i * V i a b =
        (∑ i : Fin 7, if i.val < k then d i * V i a b else 0) +
        (∑ j : Fin 7, if k ≤ j.val then d j * V j a b else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val < k
      · have hnk : ¬ k ≤ i.val := by omega
        simp [hi, hnk]
      · have hk' : k ≤ i.val := by omega
        simp [hi, hk']
    have hlt : ∑ i : Fin k, α i * R i a b = ∑ i : Fin 7, if i.val < k then d i * V i a b else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => ⟨i.val, lt_of_lt_of_le i.2 hk⟩)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have h0 := hmat a b
    rw [h7, ← hlt] at h0
    have hSneg : S a b = - ∑ j : Fin 7, if k ≤ j.val then d j * V j a b else 0 := by
      simp only [S, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    linarith
  exact circuit_orthant R α (fun i => hrow ⟨i.val, lt_of_lt_of_le i.2 hk⟩ i.2) S hcomb
    (fun G hG hne => polyDualStrict_pairG_pos hgen hG hne) hG hne

/-- Three-row determinant-circuit orthant corollary (`k = 3`, 3 shape rows + 4 `Z*` generators). -/
theorem three_row_of_det
    (V : Fin 7 → Fin 3 → Fin 3 → ℝ) (hV : ∀ i a b, V i a b = V i b a)
    (hrow : ∀ i : Fin 7, i.val < 3 →
      0 ≤ (-1 : ℝ) ^ (i : ℕ) * (Matrix.of ((fun r => symCoords (V r)) ∘ i.succAbove)).det)
    (hgen : PolyDualStrict (fun a b =>
      ∑ j : Fin 7, if 3 ≤ j.val then
        -((-1 : ℝ) ^ (j : ℕ) * (Matrix.of ((fun r => symCoords (V r)) ∘ j.succAbove)).det) * V j a b
      else 0))
    {G : Fin 3 → Fin 3 → ℝ} (hG : OB1Cone G) (hne : G ≠ 0) :
    0 < pairG G (V 0) ∨ 0 < pairG G (V 1) ∨ 0 < pairG G (V 2) := by
  obtain ⟨i, hi⟩ := circuit_orthant_of_det (by norm_num) V hV hrow hgen hG hne
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

/-! ### 4. Explicit rational satisfiability of `two_row_sign_literals` -/

/-- Explicit rational row `C0` (`C0 1 1 = -1 < 0`, so `C0 ∉ Z*`). -/
noncomputable def witC : Fin 3 → Fin 3 → ℝ :=
  ![ ![1, 1, -1], ![1, -1, -1], ![-1, -1, 1] ]

/-- Explicit rational row `M0` (`M0 0 0 = -1/2 < 0`, so `M0 ∉ Z*`). -/
noncomputable def witM : Fin 3 → Fin 3 → ℝ :=
  ![ ![-1 / 2, -2, 0], ![-2, 2, 0], ![0, 0, 1] ]

theorem wit_two_row {G : Fin 3 → Fin 3 → ℝ} (hG : OB1Cone G) (hne : G ≠ 0) :
    0 < pairG G witC ∨ 0 < pairG G witM := by
  refine two_row_sign_literals (C := witC) (M := witM) ?_ ?_ 0 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ hG hne
  · intro a b; fin_cases a <;> fin_cases b <;> rfl
  · intro a b; fin_cases a <;> fin_cases b <;> rfl
  · simp [symCoords, witC]
  · simp [symCoords, witC]
  · simp [symCoords, witM]; norm_num
  · simp [symCoords, witM]
  · simp [symCoords, witC, witM]
    norm_num
  · intro i
    fin_cases i
    · simp [symCoords, witC, witM]
    · simp [symCoords, witC, witM]
    · simp [symCoords, witC, witM]; norm_num
  · intro i
    fin_cases i
    · simp [symCoords, witC, witM]
    · simp [symCoords, witC, witM]; norm_num
    · simp [symCoords, witC, witM]; norm_num

/-- Non-vacuity: the identity matrix lies in `OB1Cone \ {0}`. -/
theorem wit_id_nonvacuous :
    0 < pairG (1 : Matrix (Fin 3) (Fin 3) ℝ) witC ∨
      0 < pairG (1 : Matrix (Fin 3) (Fin 3) ℝ) witM := by
  refine wit_two_row ⟨?_, ?_, ?_⟩ ?_
  · intro a b; simp [Matrix.one_apply, eq_comm]
  · intro r
    simp [Matrix.one_apply, Fin.sum_univ_three]
    nlinarith
  · intro a b hab; simp [hab]
  · intro h
    have h0 : (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 0 := congrFun (congrFun h 0) 0
    simp at h0

end Minimality.CoverOB1.Circuit
