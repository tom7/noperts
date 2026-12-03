module

public import Minimality.Type29Chamber234
public import Minimality.Type29ChamberCapFive
public import Minimality.Type29ChamberCofactor
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

/-! Four shape certificates for the first, backup, and 234 failure cones. -/

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S
open Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

namespace Chamber234Cert

/-- Corner coordinates of each vertex from 6, scaled by the positive S. -/
noncomputable def scaledVertex (N : NF29 x) : Fin 7 → Fin 3 → ℝ := by
  let S := S_sp N.s N.t
  exact ![![S * N.h0, D035_sp N.a0 N.b0 N.h0 N.s N.t, P0_sp N.a0 N.b0 N.h0 N.s N.t],
    ![0, N.s, N.t], ![S * N.h2, P2_sp N.a2 N.b2 N.h2 N.s N.t, N.D234],
    ![S, 0, 0], ![0, S, 0], ![0, 0, S], ![0, 0, 0]]

private theorem scaledVertex_vec (N : NF29 x) (i : Fin 7) :
    chamberCornerVector x (scaledVertex N i) = S_sp N.s N.t • (x i - x 6) := by
  obtain ⟨h0, h1, h2⟩ := nf29_q_coords N
  fin_cases i
  · change _ = S_sp N.s N.t • (x 0 - x 6)
    rw [h0]
    dsimp [scaledVertex, chamberCornerVector]
    module
  · change _ = S_sp N.s N.t • (x 1 - x 6)
    rw [h1]
    simp [scaledVertex, chamberCornerVector]
  · change _ = S_sp N.s N.t • (x 2 - x 6)
    rw [h2]
    dsimp [scaledVertex, chamberCornerVector, D234_sp, NF29.D234]
    module
  all_goals
    simp [scaledVertex, chamberCornerVector, sub_self]

private theorem chamberVec_sub (a b : Fin 3 → ℝ) :
    chamberCornerVector x (a - b) = chamberCornerVector x a - chamberCornerVector x b := by
  dsimp [chamberCornerVector]; module

private theorem chamberVec_smul (k : ℝ) (a : Fin 3 → ℝ) :
    chamberCornerVector x (k • a) = k • chamberCornerVector x a := by
  dsimp [chamberCornerVector]; module

noncomputable def scaledEdge (N : NF29 x) (i j : Fin 7) : Fin 3 → ℝ :=
  scaledVertex N i - scaledVertex N j

private theorem scaledEdge_vec (N : NF29 x) (i j : Fin 7) :
    chamberCornerVector x (scaledEdge N i j) = S_sp N.s N.t • (x i - x j) := by
  rw [scaledEdge, chamberVec_sub, scaledVertex_vec, scaledVertex_vec]
  module

noncomputable def firstCoeffs (N : NF29 x) : Fin 3 → ℝ :=
  (-N.dG) • scaledEdge N 0 1 - N.D02 • scaledEdge N 5 1

noncomputable def backupCoeffs (N : NF29 x) : Fin 3 → ℝ :=
  (1 - N.h2 - N.a2) • scaledEdge N 0 1 - (N.DG4 + N.b2) • scaledEdge N 5 1

noncomputable def view234Coeffs (N : NF29 x) : Fin 3 → ℝ :=
  ![0, chamber234Axis4 N, N.D234]

private theorem firstCoeffs_vec (N : NF29 x) :
    chamberCornerVector x (firstCoeffs N) = S_sp N.s N.t • N.u015_023 x := by
  rw [firstCoeffs, chamberVec_sub, chamberVec_smul, chamberVec_smul,
    scaledEdge_vec, scaledEdge_vec, u015023_decomp]
  module

private theorem backupCoeffs_vec (N : NF29 x) :
    chamberCornerVector x (backupCoeffs N) = S_sp N.s N.t • chamberBackupView N := by
  rw [backupCoeffs, chamberVec_sub, chamberVec_smul, chamberVec_smul,
    scaledEdge_vec, scaledEdge_vec, chamberBackupView]
  module

private theorem view234Coeffs_vec (N : NF29 x) :
    chamberCornerVector x (view234Coeffs N) = S_sp N.s N.t • chamber234View N := by
  rw [chamber234_coordinates]
  simp [view234Coeffs, chamberCornerVector]

noncomputable def gram (x : Fin 7 → ℝ³) : Fin 6 → ℝ :=
  ![⟪x 3 - x 6, x 3 - x 6⟫, ⟪x 4 - x 6, x 4 - x 6⟫, ⟪x 5 - x 6, x 5 - x 6⟫,
    ⟪x 3 - x 6, x 4 - x 6⟫, ⟪x 3 - x 6, x 5 - x 6⟫, ⟪x 4 - x 6, x 5 - x 6⟫]

private noncomputable def rowEval (x : Fin 7 → ℝ³) (r : Fin 6 → ℝ) : ℝ :=
  ∑ j, r j * gram x j

private theorem rowEval_gramRow (a b : Fin 3 → ℝ) :
    rowEval x (chamberGramRow a b) = ⟪chamberCornerVector x a, chamberCornerVector x b⟫ := by
  simp only [rowEval, chamberCornerVector, chamberGramRow, gram, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ← real_inner_comm (x 4 - x 6) (x 3 - x 6), ← real_inner_comm (x 5 - x 6) (x 3 - x 6),
    ← real_inner_comm (x 5 - x 6) (x 4 - x 6)]
  ring

private theorem rowEval_smul (k : ℝ) (r : Fin 6 → ℝ) :
    rowEval x (k • r) = k * rowEval x r := by
  simp only [rowEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem rowEval_add (r s : Fin 6 → ℝ) :
    rowEval x (r + s) = rowEval x r + rowEval x s := by
  simp only [rowEval, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem row_nonneg (N : NF29 x) (v : ℝ³) (b : Fin 3 → ℝ)
    (hb : chamberCornerVector x b = S_sp N.s N.t • v) (i j : Fin 7)
    (h : 0 ≤ ⟪x i - x j, v⟫) :
    0 ≤ rowEval x (chamberGramRow (scaledEdge N i j) b) := by
  rw [rowEval_gramRow, scaledEdge_vec, hb, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc]
  exact mul_nonneg (mul_self_nonneg _) h

/-- The signs force strict negativity for every positive-diagonal weak obtuse Gram matrix. -/
def StrictGramSigns (r : Fin 6 → ℝ) : Prop :=
  (∀ j ∈ ({0, 1, 2} : Finset (Fin 6)), r j ≤ 0) ∧
  (∃ j ∈ ({0, 1, 2} : Finset (Fin 6)), r j < 0) ∧
  0 ≤ r 3 ∧ 0 ≤ r 4 ∧ 0 ≤ r 5

/-- A slack column can add to diagonal entries and subtract from mixed entries. -/
def GramSlackSigns (r : Fin 6 → ℝ) : Prop :=
  (∀ j ∈ ({0, 1, 2} : Finset (Fin 6)), 0 ≤ r j) ∧ r 3 ≤ 0 ∧ r 4 ≤ 0 ∧ r 5 ≤ 0

/-- Every strict Gram sign vector reaches a negative diagonal unit
after adding signed slack and scaling by a positive number. -/
theorem strictGramSigns_iff_slack (r : Fin 6 → ℝ) :
    StrictGramSigns r ↔
      ∃ d ∈ ({0, 1, 2} : Finset (Fin 6)), ∃ a : ℝ, 0 < a ∧
        ∃ s : Fin 6 → ℝ, GramSlackSigns s ∧
          r + s = (fun j => if j = d then -a else 0) := by
  classical
  have hdis (j d : Fin 6) (hj : j = 3 ∨ j = 4 ∨ j = 5)
      (hd : d ∈ ({0, 1, 2} : Finset (Fin 6))) : j ≠ d :=
    (by decide : ∀ j d : Fin 6, (j = 3 ∨ j = 4 ∨ j = 5) →
      d ∈ ({0, 1, 2} : Finset (Fin 6)) → j ≠ d) j d hj hd
  constructor
  · rintro ⟨hr, ⟨d, hd, hneg⟩, h3, h4, h5⟩
    let s : Fin 6 → ℝ := fun j => if j = d then 0 else -r j
    refine ⟨d, hd, -r d, neg_pos.mpr hneg, s, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro j hj
      by_cases he : j = d
      · simp [s, he]
      · simpa [s, he] using hr j hj
    · simpa [s, hdis 3 d (by decide) hd] using h3
    · simpa [s, hdis 4 d (by decide) hd] using h4
    · simpa [s, hdis 5 d (by decide) hd] using h5
    · ext j
      by_cases he : j = d
      · simp [s, he]
      · simp [s, he]
  · rintro ⟨d, hd, a, ha, s, ⟨hs, h3, h4, h5⟩, he⟩
    have hcoord (j : Fin 6) : r j + s j = if j = d then -a else 0 :=
      congrFun he j
    have hmix (j : Fin 6) (hj : j = 3 ∨ j = 4 ∨ j = 5) (hjs : s j ≤ 0) :
        0 ≤ r j := by
      have h := hcoord j
      rw [ite_eq_right (hdis j d hj hd)] at h
      linarith only [h, hjs]
    refine ⟨?_, ⟨d, hd, ?_⟩, hmix 3 (by decide) h3, hmix 4 (by decide) h4,
      hmix 5 (by decide) h5⟩
    · intro j hj
      have h := hcoord j
      have hj' := hs j hj
      by_cases hh : j = d
      · rw [ite_eq_left hh] at h
        linarith only [h, ha, hj']
      · rw [ite_eq_right hh] at h
        linarith only [h, hj']
    · have h := hcoord d
      rw [ite_eq_left rfl] at h
      linarith only [h, ha, hs d hd]

/-- The signed coordinate columns used in Gram certificates. -/
def gramSlackColumn (i j : Fin 6) : ℝ :=
  if i = j then (if i.val < 3 then 1 else -1) else 0

private theorem gramSlackColumn_sum (s : Fin 6 → ℝ) :
    (∑ i, (if i.val < 3 then s i else -s i) • gramSlackColumn i) = s := by
  classical
  ext j
  simp only [gramSlackColumn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : j.val < 3 <;> simp [h]

/-- The six fixed columns generate all allowed slack vectors. -/
theorem gramSlackSigns_eq_columns (s : Fin 6 → ℝ) (hs : GramSlackSigns s) :
    ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧
      s = ∑ i, w i • gramSlackColumn i := by
  classical
  let w : Fin 6 → ℝ := fun i => if i.val < 3 then s i else -s i
  refine ⟨w, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [w] using hs.1 0 (by decide)
    · simpa [w] using hs.1 1 (by decide)
    · simpa [w] using hs.1 2 (by decide)
    · simpa [w] using hs.2.1
    · simpa [w] using hs.2.2.1
    · simpa [w] using hs.2.2.2
  · exact (gramSlackColumn_sum s).symm

open Submodule in
theorem gramSlackColumn_span : span ℝ (Set.range gramSlackColumn) = ⊤ := by
  apply top_unique
  intro s _
  rw [← gramSlackColumn_sum s]
  apply sum_mem
  intro i _
  exact smul_mem _ _ (subset_span (Set.mem_range_self i))

/-- The weak Gram search retains only the signs and the homogeneous
failure rows. Diagonal positivity can be imposed separately. -/
def WeakGramFailure {ι : Type*} (row : ι → Fin 6 → ℝ) (g : Fin 6 → ℝ) : Prop :=
  GramSlackSigns g ∧ ∀ i, 0 ≤ ∑ j, row i j * g j

/-- A simultaneous choice of failure rows is infeasible with all three
diagonals positive exactly when one of the three individual targets
rules it out. If every individual test has a witness, their sum
satisfies the same rows and has all three diagonals positive. -/
theorem weakGramFailure_targets {ι : Type*} (row : ι → Fin 6 → ℝ) :
    (¬ ∃ g, WeakGramFailure row g ∧ ∀ d ∈ ({0, 1, 2} : Finset (Fin 6)), 0 < g d) ↔
      ∃ d ∈ ({0, 1, 2} : Finset (Fin 6)), ¬ ∃ g, WeakGramFailure row g ∧ 0 < g d := by
  classical
  constructor
  · intro h
    by_contra! hnone
    obtain ⟨g₀, ⟨h₀, hr₀⟩, hp₀⟩ := hnone 0 (by decide)
    obtain ⟨g₁, ⟨h₁, hr₁⟩, hp₁⟩ := hnone 1 (by decide)
    obtain ⟨g₂, ⟨h₂, hr₂⟩, hp₂⟩ := hnone 2 (by decide)
    apply h
    refine ⟨g₀ + g₁ + g₂, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro d hd
      exact add_nonneg (add_nonneg (h₀.1 d hd) (h₁.1 d hd)) (h₂.1 d hd)
    · exact add_nonpos (add_nonpos h₀.2.1 h₁.2.1) h₂.2.1
    · exact add_nonpos (add_nonpos h₀.2.2.1 h₁.2.2.1) h₂.2.2.1
    · exact add_nonpos (add_nonpos h₀.2.2.2 h₁.2.2.2) h₂.2.2.2
    · intro i
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      exact add_nonneg (add_nonneg (hr₀ i) (hr₁ i)) (hr₂ i)
    · intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hp₀ (h₁.1 0 (by decide)))
          (h₂.1 0 (by decide))
      · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (h₀.1 1 (by decide)) hp₁)
          (h₂.1 1 (by decide))
      · exact add_pos_of_nonneg_of_pos (add_nonneg (h₀.1 2 (by decide)) (h₁.1 2 (by decide))) hp₂
  · rintro ⟨d, hd, h⟩ ⟨g, hg, hp⟩
    exact h ⟨g, hg, hp d hd⟩

/-- A conic combination of finitely many columns can be reduced to
independent columns by subtracting a relation until a weight vanishes. -/
theorem gramColumns_independent_support {ι : Type*} (row : ι → Fin 6 → ℝ)
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ t ⊆ s, ∃ c : ι → ℝ, (∀ i ∈ t, 0 ≤ c i) ∧
      LinearIndepOn ℝ row (t : Set ι) ∧
      ∑ i ∈ t, c i • row i = ∑ i ∈ s, w i • row i := by
  classical
  induction s using Finset.strongInduction generalizing w with
  | H s ih =>
    by_cases hs : LinearIndepOn ℝ row (s : Set ι)
    · exact ⟨s, le_rfl, w, hw, hs, rfl⟩
    obtain ⟨f, hf, j, hj, hfj⟩ := not_linearIndepOn_finset_iff.mp hs
    have hrel : ∃ g : ι → ℝ, (∑ i ∈ s, g i • row i) = 0 ∧ ∃ j ∈ s, 0 < g j := by
      rcases lt_or_gt_of_ne hfj with hn | hp
      · refine ⟨fun i => -f i, ?_, j, hj, neg_pos.mpr hn⟩
        simp only [neg_smul, Finset.sum_neg_distrib, hf, neg_zero]
      · exact ⟨f, hf, j, hj, hp⟩
    obtain ⟨g, hg, j, hj, hgj⟩ := hrel
    let pos := s.filter fun i => 0 < g i
    have hpos : pos.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hgj⟩⟩
    obtain ⟨k, hk, hmin⟩ := pos.exists_min_image (fun i => w i / g i) hpos
    obtain ⟨hks, hkg⟩ := Finset.mem_filter.mp hk
    let a := w k / g k
    let v := fun i => w i - a * g i
    have ha : 0 ≤ a := div_nonneg (hw k hks) hkg.le
    have hv (i : ι) (hi : i ∈ s) : 0 ≤ v i := by
      apply sub_nonneg.mpr
      by_cases hp : 0 < g i
      · exact (le_div_iff₀ hp).mp (hmin i (Finset.mem_filter.mpr ⟨hi, hp⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hp)).trans (hw i hi)
    have hzero : v k = 0 := by
      simp [v, a, div_mul_cancel₀ _ hkg.ne']
    have heq : ∑ i ∈ s.erase k, v i • row i = ∑ i ∈ s, w i • row i := by
      have hterm : v k • row k = 0 := by rw [hzero, zero_smul]
      rw [Finset.sum_erase s hterm]
      simp only [v, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hg, smul_zero, sub_zero]
    obtain ⟨t, ht, c, hc, hind, hsum⟩ :=
      ih (s.erase k) (Finset.erase_ssubset hks) v
        (fun i hi => hv i (Finset.mem_of_mem_erase hi))
    exact ⟨t, ht.trans (Finset.erase_subset k s), c, hc, hind, hsum.trans heq⟩

open Submodule in
/-- For a spanning family of columns, any nonnegative solution has
a nonsingular six-column witness with nonnegative Cramer signs. -/
theorem gramColumns_cramer_complete {ι : Type*} [Fintype ι] (row : ι → Fin 6 → ℝ)
    (hspan : span ℝ (Set.range row) = ⊤) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (target : Fin 6 → ℝ) (htarget : ∑ i, w i • row i = target) :
    ∃ j : Fin 6 → ι, let A : Matrix (Fin 6) (Fin 6) ℝ := fun k i => row (j i) k
      A.det ≠ 0 ∧ ∀ i, 0 ≤ A.det * A.cramer target i := by
  classical
  obtain ⟨s, _, c, hc, hind, hs⟩ :=
    gramColumns_independent_support row Finset.univ w (fun i _ => hw i)
  let T := hind.extend (Set.subset_univ _)
  have hsub : (s : Set ι) ⊆ T := hind.subset_extend (Set.subset_univ _)
  have hT : LinearIndepOn ℝ row T := hind.linearIndepOn_extend (Set.subset_univ _)
  have hspanT : span ℝ (row '' T) = ⊤ := by
    simpa [T, Set.image_univ, hspan] using
      hind.span_image_extend_eq_span_image (Set.subset_univ (s : Set ι))
  have hT' : LinearIndependent ℝ (fun i : T => row i) := hT
  have hcard : Fintype.card T = 6 := by
    have hh := finrank_span_eq_card hT'
    change Module.finrank ℝ (span ℝ (Set.range (T.domRestrict row))) = _ at hh
    rw [Set.range_restrict, hspanT, finrank_top, Module.finrank_pi] at hh
    simpa using hh.symm
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let A : Matrix (Fin 6) (Fin 6) ℝ := fun k i => row (e i : ι) k
  have hA : LinearIndependent ℝ A.col := hT'.comp e e.injective
  have hdet : A.det ≠ 0 :=
    Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_col_iff.mp hA)
  let v : ι → ℝ := fun i => if i ∈ s then c i else 0
  let z : Fin 6 → ℝ := fun i => v (e i)
  have hz (i : Fin 6) : 0 ≤ z i := by
    dsimp [z, v]
    split
    · exact hc _ ‹_›
    · exact le_rfl
  have hsum : ∑ i : Fin 6, z i • row (e i : ι) = target := by
    calc
      _ = ∑ i : T, v i • row i := e.sum_comp (fun i : T => v i • row i)
      _ = ∑ i ∈ T.toFinset, v i • row i :=
        (Finset.sum_subtype T.toFinset (by simp) (fun i => v i • row i)).symm
      _ = ∑ i ∈ s, v i • row i := by
        symm
        apply Finset.sum_subset (fun i hi => Set.mem_toFinset.mpr (hsub hi))
        intro i _ hi
        simp [v, hi]
      _ = ∑ i ∈ s, c i • row i := by
        exact Finset.sum_congr rfl (fun i hi => by simp [v, hi])
      _ = target := hs.trans (by simpa using htarget)
  have hmul : A.mulVec z = target := by
    ext k
    simpa [Matrix.mulVec, dotProduct, A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      using congrFun hsum k
  have hc' : A.cramer target = A.det • z := by
    apply Matrix.mulVec_injective_iff.mpr hA
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hmul]
  refine ⟨fun i => e i, hdet, fun i => ?_⟩
  change 0 ≤ A.det * A.cramer target i
  rw [hc']
  change 0 ≤ A.det * (A.det * z i)
  rw [← mul_assoc, ← pow_two]
  exact mul_nonneg (sq_nonneg _) (hz i)

open Submodule in
/-- Every Gram certificate has a nonsingular basis among its depth rows
and the six signed slack columns. The selected diagonal is unchanged. -/
theorem strictGramSigns_has_cramer_basis {ι : Type*} [Fintype ι] (row : ι → Fin 6 → ℝ)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (d : Fin 6)
    (a : ℝ) (ha : 0 < a) (slack : Fin 6 → ℝ) (hs : GramSlackSigns slack)
    (he : (∑ i, w i • row i) + slack = fun j => if j = d then -a else 0) :
    ∃ j : Fin 6 → ι ⊕ Fin 6,
      let A : Matrix (Fin 6) (Fin 6) ℝ := fun k i => Sum.elim row gramSlackColumn (j i) k
      A.det ≠ 0 ∧ ∀ i, 0 ≤ A.det * A.cramer (fun j => if j = d then -1 else 0) i := by
  obtain ⟨v, hv, hvsum⟩ := gramSlackSigns_eq_columns slack hs
  let cols : ι ⊕ Fin 6 → Fin 6 → ℝ := Sum.elim row gramSlackColumn
  have hspan : span ℝ (Set.range cols) = ⊤ := by
    apply top_unique
    rw [← gramSlackColumn_span]
    apply span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨Sum.inr i, rfl⟩
  let weights : ι ⊕ Fin 6 → ℝ := Sum.elim (fun i => a⁻¹ * w i) (fun i => a⁻¹ * v i)
  apply gramColumns_cramer_complete cols hspan weights
  · rintro (i | i)
    · exact mul_nonneg (inv_nonneg.mpr ha.le) (hw i)
    · exact mul_nonneg (inv_nonneg.mpr ha.le) (hv i)
  · rw [Fintype.sum_sum_type]
    simp only [weights, cols, Sum.elim_inl, Sum.elim_inr, ← smul_smul, ← Finset.smul_sum,
      ← smul_add, ← hvsum, he]
    ext j
    by_cases hj : j = d <;> simp [hj, ha.ne']

/-- A determinant test for a fixed choice of six depth and slack columns.
Multiplying the Cramer numerators by the determinant avoids division
and works for either orientation. -/
theorem strictGramSigns_of_cramer (row : Fin 6 → Fin 6 → ℝ) (depth : Fin 6 → Bool)
    (slack : Fin 6 → Fin 6 → ℝ)
    (hslack : ∀ i, depth i = false → GramSlackSigns (slack i))
    (d : Fin 6) (hd : d ∈ ({0, 1, 2} : Finset (Fin 6)))
    (A : Matrix (Fin 6) (Fin 6) ℝ)
    (hA : ∀ j i, A j i = if depth i then row i j else slack i j)
    (hdet : A.det ≠ 0)
    (hn : ∀ i, 0 ≤ A.det * A.cramer (fun j => if j = d then -1 else 0) i) :
    ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, depth i = false → w i = 0) ∧
      StrictGramSigns (∑ i, w i • row i) := by
  let target : Fin 6 → ℝ := fun j => if j = d then -1 else 0
  let u : Fin 6 → ℝ := fun i => A.det * A.cramer target i
  let w : Fin 6 → ℝ := fun i => if depth i then u i else 0
  let z : Fin 6 → ℝ := fun i => if depth i then 0 else u i
  have hu (i : Fin 6) : 0 ≤ u i := hn i
  have hw (i : Fin 6) : 0 ≤ w i := by dsimp [w]; split <;> simp [hu]
  have hz (i : Fin 6) : 0 ≤ z i := by dsimp [z]; split <;> simp [hu]
  have he (j : Fin 6) :
      (∑ i, w i * row i j) + (∑ i, z i * slack i j) = A.det ^ 2 * target j := by
    have h := congrFun (Matrix.mulVec_cramer A target) j
    change (∑ i, A j i * A.cramer target i) = A.det * target j at h
    calc
      _ = ∑ i, (w i * row i j + z i * slack i j) := Finset.sum_add_distrib.symm
      _ = A.det * ∑ i, A j i * A.cramer target i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hA]
        cases hi : depth i <;> simp [w, z, u, hi] <;> ring
      _ = _ := by rw [h]; ring
  have hl (j : Fin 6) (hj : j ∈ ({0, 1, 2} : Finset (Fin 6))) :
      0 ≤ ∑ i, z i * slack i j := by
    apply Finset.sum_nonneg
    intro i _
    cases hi : depth i
    · exact mul_nonneg (hz i) ((hslack i hi).1 j hj)
    · simp [z, hi]
  have hm (j : Fin 6) (hj : j = 3 ∨ j = 4 ∨ j = 5) :
      ∑ i, z i * slack i j ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    cases hi : depth i
    · apply mul_nonpos_of_nonneg_of_nonpos (hz i)
      obtain ⟨_, h3, h4, h5⟩ := hslack i hi
      rcases hj with rfl | rfl | rfl <;> assumption
    · simp [z, hi]
  refine ⟨w, hw, fun i hi => by simp [w, hi], (strictGramSigns_iff_slack _).2 ?_⟩
  refine ⟨d, hd, A.det ^ 2, sq_pos_of_ne_zero hdet, ∑ i, z i • slack i, ?_, ?_⟩
  · simpa only [GramSlackSigns, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (show (∀ j ∈ ({0, 1, 2} : Finset (Fin 6)), 0 ≤ ∑ i, z i * slack i j) ∧
        (∑ i, z i * slack i 3) ≤ 0 ∧ (∑ i, z i * slack i 4) ≤ 0 ∧
        (∑ i, z i * slack i 5) ≤ 0 from ⟨hl, hm 3 (by decide), hm 4 (by decide), hm 5 (by decide)⟩)
  · ext j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [he j]
    by_cases hj : j = d <;> simp [target, hj]

/-- A Gram sign certificate can be replayed using at most seven rows.
The chosen indices can depend on the certificate. -/
theorem sparse_strictGramSigns {ι : Type*} [Fintype ι] (row : ι → Fin 6 → ℝ)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : StrictGramSigns (∑ i, w i • row i)) :
    ∃ l ≤ 7, ∃ (j : Fin l → ι) (c : Fin l → ℝ), (∀ i, 0 ≤ c i) ∧
      StrictGramSigns (∑ i, c i • row (j i)) := by
  classical
  let a := ∑ i, w i
  have ha : 0 < a := by
    have hnonneg : 0 ≤ a := Finset.sum_nonneg fun i _ => hw i
    by_contra! hn
    have hz : ∑ i, w i = 0 := le_antisymm hn hnonneg
    have hzero (i : ι) : w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hw j).mp hz i (mem_univ i)
    obtain ⟨i, _, hi⟩ := hs.2.1
    simp [hzero] at hi
  let v := ∑ i, (w i / a) • row i
  have hmem : v ∈ convexHull ℝ (Set.range row) := by
    apply mem_convexHull_of_exists_fintype (fun i => w i / a) row
    · exact fun i => div_nonneg (hw i) ha.le
    · rw [← Finset.sum_div, div_self ha.ne']
    · exact Set.mem_range_self
    · rfl
  obtain ⟨κ, hκ, z, c, hz, hind, hc, _, he⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  let _ := hκ
  have hdim : Fintype.card κ ≤ 7 := by
    have h := hind.card_le_finrank_succ
    have hd := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
    rw [Module.finrank_pi] at hd
    norm_num at hd
    omega
  have hr (i : κ) : ∃ j, row j = z i := hz (Set.mem_range_self i)
  choose j hj using hr
  let e := (Fintype.equivFin κ).symm
  refine ⟨Fintype.card κ, hdim, j ∘ e, fun i => a * c (e i),
    fun i => mul_nonneg ha.le (hc (e i)).le, ?_⟩
  have hv : a • v = ∑ i, w i • row i := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, mul_comm a, div_mul_cancel₀ _ ha.ne']
  rw [← hv, ← he, Finset.smul_sum] at hs
  convert hs using 1
  simpa only [Function.comp_apply, hj, smul_smul] using
    e.sum_comp (fun i => (a * c i) • z i)

private theorem rowEval_neg (N : NF29 x) (hOB : OB6 x) (r : Fin 6 → ℝ)
    (h : StrictGramSigns r) : rowEval x r < 0 := by
  have hp (j : Fin 6) (hj : j ∈ ({0, 1, 2} : Finset (Fin 6))) : 0 < gram x j := by
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    all_goals
      exact real_inner_self_pos.mpr (sub_ne_zero.mpr (fun he => absurd (N.inj he) (by decide)))
  obtain ⟨hdiag, ⟨k, hk, hn⟩, h3, h4, h5⟩ := h
  apply Finset.sum_neg'
  · intro j _
    fin_cases j
    · exact mul_nonpos_of_nonpos_of_nonneg (hdiag 0 (by decide)) (hp 0 (by decide)).le
    · exact mul_nonpos_of_nonpos_of_nonneg (hdiag 1 (by decide)) (hp 1 (by decide)).le
    · exact mul_nonpos_of_nonpos_of_nonneg (hdiag 2 (by decide)) (hp 2 (by decide)).le
    · exact mul_nonpos_of_nonneg_of_nonpos h3 hOB.1
    · exact mul_nonpos_of_nonneg_of_nonpos h4 hOB.2.1
    · exact mul_nonpos_of_nonneg_of_nonpos h5 hOB.2.2
  · exact ⟨k, mem_univ _, mul_neg_of_neg_of_pos hn (hp k hk)⟩

noncomputable def rowFirst (N : NF29 x) (i j : Fin 7) : Fin 6 → ℝ :=
  chamberGramRow (scaledEdge N i j) (firstCoeffs N)
noncomputable def rowBackup (N : NF29 x) (i j : Fin 7) : Fin 6 → ℝ :=
  chamberGramRow (scaledEdge N i j) (backupCoeffs N)
noncomputable def row234 (N : NF29 x) (i j : Fin 7) : Fin 6 → ℝ :=
  chamberGramRow (scaledEdge N i j) (view234Coeffs N)

/-- Positively combine the opposed axial slopes of the first 1−0 and backup 2−4 rows. -/
noncomputable def axialRow (N : NF29 x) : Fin 6 → ℝ :=
  (N.h2 * (1 - N.h2 - N.a2)) • rowFirst N 1 0 + (N.h0 * (-N.dG)) • rowBackup N 2 4

/-- The shared signed combination eliminates the axial Gram entry identically. -/
theorem axialRow_zero (N : NF29 x) : axialRow N 0 = 0 := by
  dsimp [axialRow, rowFirst, rowBackup, chamberGramRow, scaledEdge, firstCoeffs, backupCoeffs,
    scaledVertex]
  ring


def ConeSignCertificate (a b c : Fin 6 → ℝ) : Prop :=
  ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ StrictGramSigns (u • a + v • b + w • c)

private theorem coneCertificate_false (N : NF29 x) (hOB : OB6 x) (a b c : Fin 6 → ℝ)
    (h : ConeSignCertificate a b c) (ha : 0 ≤ rowEval x a)
    (hb : 0 ≤ rowEval x b) (hc : 0 ≤ rowEval x c) : False := by
  obtain ⟨u, v, w, hu, hv, hw, hsign⟩ := h
  have hneg := rowEval_neg N hOB _ hsign
  rw [rowEval_add, rowEval_add, rowEval_smul, rowEval_smul, rowEval_smul] at hneg
  linarith only [hneg, mul_nonneg hu ha, mul_nonneg hv hb, mul_nonneg hw hc]

/-- Four signed combinations of the fixed shape rows suffice for all five cones. -/
def Chamber234Cover (N : NF29 x) : Prop :=
  ConeSignCertificate (axialRow N) (row234 N 0 2) (rowFirst N 1 4) ∧
  ConeSignCertificate (axialRow N) (row234 N 6 2) 0 ∧
  ConeSignCertificate (axialRow N) (row234 N 5 0) (rowBackup N 1 4) ∧
  ConeSignCertificate (axialRow N) (row234 N 5 2) 0

theorem lexAny_of_chamber234Cover (N : NF29 x) (hOB : OB6 x)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hb : ChamberBackupCell N) (h234 : Chamber234Cell N) (h : Chamber234Cover N) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  have h1 := cone015023_of_not_lexAny N hc hf hn
  have h2 := chamberBackup_rows_of_not_lexAny N hb hn
  have hFirst i j (hh : ⟪x j, N.u015_023 x⟫ ≤ ⟪x i, N.u015_023 x⟫) :
      0 ≤ rowEval x (rowFirst N i j) :=
    row_nonneg N _ _ (firstCoeffs_vec N) i j (by rw [inner_sub_left, sub_nonneg]; exact hh)
  have hBackup i j (hh : ⟪x j, chamberBackupView N⟫ ≤ ⟪x i, chamberBackupView N⟫) :
      0 ≤ rowEval x (rowBackup N i j) :=
    row_nonneg N _ _ (backupCoeffs_vec N) i j (by rw [inner_sub_left, sub_nonneg]; exact hh)
  have hAxial : 0 ≤ rowEval x (axialRow N) := by
    rw [axialRow, rowEval_add, rowEval_smul, rowEval_smul]
    exact add_nonneg (mul_nonneg (mul_nonneg N.hh2.le hb.1.le) (hFirst 1 0 h1.1))
      (mul_nonneg (mul_nonneg N.hh0.le (neg_nonneg.mpr hc.1.le)) (hBackup 2 4 h2.2.2.2))
  have hRow i j (hh : chamber234Depth N j ≤ chamber234Depth N i) :
      0 ≤ rowEval x (row234 N i j) := by
    apply row_nonneg N _ _ (view234Coeffs_vec N) i j
    rw [chamber234Depth, chamber234Depth, inner_sub_left, inner_sub_left, sub_le_sub_iff_right] at hh
    rwa [inner_sub_left, sub_nonneg]
  have hz : 0 ≤ rowEval x 0 := by simp [rowEval]
  have hz6 : chamber234Depth N 6 = 0 := by simp [chamber234Depth]
  rcases chamber234_failure_of_not_lexAny N h234 hn with hF | hF | hF | hF | hF
  · exact coneCertificate_false N hOB _ _ _ h.1 hAxial (hRow 0 2 hF.1) (hFirst 1 4 h1.2.2.1)
  · exact coneCertificate_false N hOB _ _ _ h.1 hAxial (hRow 0 2 hF.1) (hFirst 1 4 h1.2.2.1)
  · exact coneCertificate_false N hOB _ _ _ h.2.1 hAxial (hRow 6 2 (hz6 ▸ hF.2.1)) hz
  · exact coneCertificate_false N hOB _ _ _ h.2.2.1 hAxial (hRow 5 0 hF.2.1)
      (hBackup 1 4 h2.2.2.1)
  · exact coneCertificate_false N hOB _ _ _ h.2.2.2 hAxial (hRow 5 2 hF.2.1) hz

/-- The row 2−4 at the fifth-edge quad, in the same scaling as the
other rows. -/
noncomputable def rowCapFive (N : NF29 x) : Fin 6 → ℝ :=
  chamberGramRow (scaledEdge N 2 4) ![0, 0, S_sp N.s N.t]

/-- Combine the first, backup, and fifth-edge rows with up to two
rows from a failure cone of the 02465 view. -/
def CapFiveConeCertificate (N : NF29 x) (a b : Fin 6 → ℝ) : Prop :=
  ∃ u v w y z : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ y ∧ 0 ≤ z ∧
    StrictGramSigns
      (u • rowFirst N 1 0 + v • rowBackup N 2 4 + w • rowCapFive N + y • a + z • b)

def Chamber234CapFiveCover (N : NF29 x) : Prop :=
  CapFiveConeCertificate N (row234 N 0 2) 0 ∧
  CapFiveConeCertificate N (row234 N 6 2) (row234 N 6 5) ∧
  CapFiveConeCertificate N (row234 N 5 0) (row234 N 5 6) ∧
  CapFiveConeCertificate N (row234 N 5 2) 0

theorem lexAny_of_chamber234CapFiveCover (N : NF29 x) (hOB : OB6 x)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (hb : ChamberBackupCell N) (h234 : Chamber234Cell N)
    (hDepth : ¬ LexAny29 (s0x_fac29 N.facets) → ⟪x 4, x 5 - x 6⟫ ≤ ⟪x 2, x 5 - x 6⟫)
    (h : Chamber234CapFiveCover N) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  have hfirst : 0 ≤ rowEval x (rowFirst N 1 0) := by
    apply row_nonneg N _ _ (firstCoeffs_vec N) 1 0
    rw [inner_sub_left, sub_nonneg]
    exact (cone015023_of_not_lexAny N hc hf hn).1
  have hbackup : 0 ≤ rowEval x (rowBackup N 2 4) := by
    apply row_nonneg N _ _ (backupCoeffs_vec N) 2 4
    rw [inner_sub_left, sub_nonneg]
    exact (chamberBackup_rows_of_not_lexAny N hb hn).2.2.2
  have hcap : 0 ≤ rowEval x (rowCapFive N) := by
    have hv : chamberCornerVector x ![0, 0, S_sp N.s N.t] =
        S_sp N.s N.t • (x 5 - x 6) := by simp [chamberCornerVector]
    apply row_nonneg N _ _ hv 2 4
    rw [inner_sub_left, sub_nonneg]
    exact hDepth hn
  have hRow i j (hh : chamber234Depth N j ≤ chamber234Depth N i) :
      0 ≤ rowEval x (row234 N i j) := by
    apply row_nonneg N _ _ (view234Coeffs_vec N) i j
    rw [chamber234Depth, chamber234Depth, inner_sub_left, inner_sub_left, sub_le_sub_iff_right] at hh
    rwa [inner_sub_left, sub_nonneg]
  have hzero : 0 ≤ rowEval x 0 := by simp [rowEval]
  have hz6 : chamber234Depth N 6 = 0 := by simp [chamber234Depth]
  have close (a b : Fin 6 → ℝ) (hh : CapFiveConeCertificate N a b)
      (ha : 0 ≤ rowEval x a) (hb' : 0 ≤ rowEval x b) : False := by
    obtain ⟨u, v, w, y, z, hu, hv, hw, hy, hz, hsign⟩ := hh
    have hneg := rowEval_neg N hOB _ hsign
    simp only [rowEval_add, rowEval_smul] at hneg
    linarith only [hneg, mul_nonneg hu hfirst, mul_nonneg hv hbackup,
      mul_nonneg hw hcap, mul_nonneg hy ha, mul_nonneg hz hb']
  rcases chamber234_failure_of_not_lexAny N h234 hn with hF | hF | hF | hF | hF
  · exact close _ _ h.1 (hRow 0 2 hF.1) hzero
  · exact close _ _ h.1 (hRow 0 2 hF.1) hzero
  · exact close _ _ h.2.1 (hRow 6 2 (hz6 ▸ hF.2.1)) (hRow 6 5 (hz6 ▸ hF.2.2.2))
  · exact close _ _ h.2.2.1 (hRow 5 0 hF.2.1) (hRow 5 6 (hz6 ▸ hF.2.2.2))
  · exact close _ _ h.2.2.2 (hRow 5 2 hF.2.1) hzero

/-- Omit Gram coefficients whose metric entries vanish. -/
def eraseGramEntries (zeros : Finset (Fin 6)) (r : Fin 6 → ℝ) : Fin 6 → ℝ :=
  fun j => if j ∈ zeros then 0 else r j

/-- Replay a conic combination against the obtuse signs and prescribed
zero entries in the corner Gram matrix. -/
theorem gramRows_false_with_zeros {ι : Type*} [Fintype ι] (N : NF29 x) (hOB : OB6 x)
    (left right : ι → Fin 7) (ray : ι → Fin 3 → ℝ) (weight : ι → ℝ)
    (hw : ∀ i, 0 ≤ weight i)
    (zeros : Finset (Fin 6)) (hz : ∀ j ∈ zeros, gram x j = 0)
    (hsign : StrictGramSigns (eraseGramEntries zeros
      (∑ i, weight i • chamberGramRow (scaledEdge N (left i) (right i)) (ray i))))
    (hdepth : ∀ i, 0 ≤ ⟪x (left i) - x (right i), chamberCornerVector x (ray i)⟫) :
    False := by
  let r := fun i => chamberGramRow (scaledEdge N (left i) (right i)) (ray i)
  have hrow (i : ι) : 0 ≤ rowEval x (r i) := by
    change 0 ≤ rowEval x (chamberGramRow (scaledEdge N (left i) (right i)) (ray i))
    rw [rowEval_gramRow, scaledEdge_vec, real_inner_smul_left]
    exact mul_nonneg (sub_pos.mpr N.hst).le (hdepth i)
  have hs : rowEval x (∑ i, weight i • r i) = ∑ i, weight i * rowEval x (r i) := by
    calc
      _ = ∑ j, ∑ i, weight i * r i j * gram x j := by
        simp only [rowEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      _ = _ := by rw [Finset.sum_comm]; simp only [rowEval, Finset.mul_sum, mul_assoc]
  have he (v : Fin 6 → ℝ) : rowEval x (eraseGramEntries zeros v) = rowEval x v := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ zeros
    · simp [eraseGramEntries, hj, hz j hj]
    · simp [eraseGramEntries, hj]
  have hn := rowEval_neg N hOB _ hsign
  rw [he] at hn
  change rowEval x (∑ i, weight i • r i) < 0 at hn
  rw [hs] at hn
  exact (not_lt_of_ge (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hrow i))) hn

/-- Replay a finite conic combination against the weak obtuse signs. -/
theorem gramRows_false {ι : Type*} [Fintype ι] (N : NF29 x) (hOB : OB6 x)
    (left right : ι → Fin 7) (ray : ι → Fin 3 → ℝ) (weight : ι → ℝ)
    (hw : ∀ i, 0 ≤ weight i)
    (hsign : StrictGramSigns
      (∑ i, weight i • chamberGramRow (scaledEdge N (left i) (right i)) (ray i)))
    (hdepth : ∀ i, 0 ≤ ⟪x (left i) - x (right i), chamberCornerVector x (ray i)⟫) :
    False := by
  have he (r : Fin 6 → ℝ) : eraseGramEntries ∅ r = r := by
    funext j
    simp [eraseGramEntries]
  apply gramRows_false_with_zeros N hOB left right ray weight hw ∅ (by simp) _ hdepth
  rw [he]
  exact hsign

end Chamber234Cert

export Chamber234Cert (Chamber234Cover lexAny_of_chamber234Cover
  Chamber234CapFiveCover lexAny_of_chamber234CapFiveCover)

end Minimality.H29
