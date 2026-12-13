module

public import Minimality.GlueChain
public import Minimality.FootView012b
public import Minimality.Type24ChamberAssembly
public import Minimality.Type24CornerOpen

/-!
# HT231 (`A318` G14): Geometric Chain Assembly over `CoreRestDomain`

Defines the geometric box predicates (`BoxL1`, `BoxL2`, `BoxL3`, `BoxL1a`, `BoxL1b`, and `pi24` mirrors
`BoxR1`, `BoxR2`, `BoxR3`, `BoxR1a`, `BoxR1b`) and the named `CoreRestDomain`-restricted tail/glue
predicates (`ChainGlueG0a`, `ChainGlueG9_126up`, `ChainTailG10`, `ChainTailG11`, `ChainTailG12`,
`ChainTailG13`), and proves:

- `coreRest_of_tails`:
  `ChainGlueG0a → ChainGlueG9_126up → ChainTailG10 → ChainTailG11 → ChainTailG12 → ChainTailG13 → CoreRest`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24.SAT Minimality.T24.Corner
open Minimality.T24.Sym Minimality.T24.Kenobi Minimality.T24.Z0
open Minimality.T24.ChamberAssembly
open Minimality.Frame Minimality.CoverOB1 Minimality.TailK2Close
open Minimality.FootView012 Minimality.FootView012b
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain

namespace Minimality.ChainAssembly

/-! ### 1. Geometric box predicates (`A318` Section 2) -/

/-- Closed box `cl(L1)`: `n_4 · V ≤ 0 ∧ n_7 · V ≤ 0`. -/
@[expose] public def BoxL1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 4, V012 x⟫ ≤ 0 ∧ ⟪F.N 7, V012 x⟫ ≤ 0

/-- Box `L2` (closed in `n_4`, open in `n_7`): `n_4 · V ≤ 0 ∧ 0 < n_7 · V`. -/
@[expose] public def BoxL2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 4, V012 x⟫ ≤ 0 ∧ 0 < ⟪F.N 7, V012 x⟫

/-- Box `L3` (open in `n_4`, closed in `n_7`): `0 < n_4 · V ∧ n_7 · V ≤ 0`. -/
@[expose] public def BoxL3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 4, V012 x⟫ ∧ ⟪F.N 7, V012 x⟫ ≤ 0

/-- Sub-box `cl(L1a)`: `BoxL1` with `h4 > 1 ∧ h3 > 1` (`1 < Yf x 4 0 + Yf x 4 1` and `1 < Yf x 3 0 + Yf x 3 1`). -/
@[expose] public def BoxL1a (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL1 x F ∧ 1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 3 0 + Yf x 3 1

/-- Residual sub-box `cl(L1b)`: `BoxL1` outside `L1a`. -/
@[expose] public def BoxL1b (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL1 x F ∧ ¬ (1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 3 0 + Yf x 3 1)

/-- `pi24` mirror box `cl(R1)`. -/
@[expose] public def BoxR1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL1 (x ∘ pi24) (sym24 F)

/-- `pi24` mirror box `R2`. -/
@[expose] public def BoxR2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL2 (x ∘ pi24) (sym24 F)

/-- `pi24` mirror box `R3`. -/
@[expose] public def BoxR3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL3 (x ∘ pi24) (sym24 F)

/-- `pi24` mirror sub-box `cl(R1a)`. -/
@[expose] public def BoxR1a (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL1a (x ∘ pi24) (sym24 F)

/-- `pi24` mirror sub-box `cl(R1b)`. -/
@[expose] public def BoxR1b (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  BoxL1b (x ∘ pi24) (sym24 F)

/-! ### 2. Named glue & hypothesis tail `Prop`s (`A318` / `A320`) -/

private theorem facetCell_pert {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hFC : ¬ FacetCellF F) (t : Fin 9) (u w : ℝ³)
    (ht : 0 < ⟪F.N t, u⟫ ∨ (⟪F.N t, u⟫ = 0 ∧ 0 < ⟪F.N t, w⟫))
    (hnb : ∀ s ∈ Minimality.T24.Z0.nb t,
      ⟪F.N s, u⟫ < 0 ∨ (⟪F.N s, u⟫ ≤ 0 ∧ ⟪F.N s, w⟫ < 0)) : False := by
  let g : Fin 9 → ℝ := fun i =>
    if ⟪F.N i, u⟫ = 0 then 1 else |⟪F.N i, u⟫| / (|⟪F.N i, w⟫| + 1)
  have hg_pos : ∀ i : Fin 9, 0 < g i := fun i => by
    dsimp only [g]
    split_ifs with h
    · norm_num
    · exact div_pos (abs_pos.mpr h) (by positivity)
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty g
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hg_pos i
  let ε : ℝ := m / 2
  have hε_pos : 0 < ε := half_pos hm_pos
  have hε_le : ∀ i : Fin 9, ⟪F.N i, u⟫ ≠ 0 → ε * |⟪F.N i, w⟫| < |⟪F.N i, u⟫| := fun i hi => by
    have hm_le : m ≤ g i := Finset.inf'_le g (Finset.mem_univ i)
    have hgi : g i = |⟪F.N i, u⟫| / (|⟪F.N i, w⟫| + 1) := by simp [g, hi]
    have hεm : ε ≤ m := half_le_self hm_pos.le
    have h1 : ε * (|⟪F.N i, w⟫| + 1) ≤ |⟪F.N i, u⟫| := by
      have hden : 0 < |⟪F.N i, w⟫| + 1 := by positivity
      exact (le_div_iff₀ hden).mp (by linarith)
    nlinarith
  refine hFC ⟨t, u + ε • w, ?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right]
    rcases ht with ht_pos | ⟨ht_zero, htw_pos⟩
    · have hbd := hε_le t ht_pos.ne'
      rw [abs_of_pos ht_pos] at hbd
      nlinarith [neg_le_abs ⟪F.N t, w⟫]
    · rw [ht_zero, zero_add]
      exact mul_pos hε_pos htw_pos
  · intro s hs
    rw [inner_add_right, real_inner_smul_right]
    rcases hnb s hs with hs_neg | ⟨hs_le, hsw_neg⟩
    · have hbd := hε_le s hs_neg.ne
      rw [abs_of_neg hs_neg] at hbd
      nlinarith [le_abs_self ⟪F.N s, w⟫]
    · nlinarith [mul_neg_of_pos_of_neg hε_pos hsw_neg]

/-- **Glue `[G0a]` `(U,U)` exclusion (one-sided):** under `OB1 x`, `¬ LCTriAny F`, and
`¬ FacetCellF F`, `(x, F)` cannot lie in the strict `(U,U)` quadrant `0 < ⟪N 4, V012⟫ ∧ 0 < ⟪N 7, V012⟫`. -/
public theorem g0a_not_uu {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hL : ¬ LCTriAny F) (hFC : ¬ FacetCellF F) :
    ¬ (0 < ⟪F.N 4, V012 x⟫ ∧ 0 < ⟪F.N 7, V012 x⟫) := by
  rintro ⟨h4, h7⟩
  obtain ⟨hA, hB, _hM22, _hmu⟩ := v012_pos_of_ob1 F hO
  have h1V : ⟪F.N 1, V012 x⟫ < 0 := by
    rw [V012_eq x, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.zero 1 0 (by decide), F.zero 1 1 (by decide),
      F.inner_sub, F.zero 1 1 (by decide), sub_self, sub_zero, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg hB (F.neg 1 2 (by decide))
  have h2V : 0 < ⟪F.N 2, V012 x⟫ := by
    rw [V012_eq x, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub, F.zero 2 0 (by decide), zero_sub,
      F.inner_sub, F.zero 2 2 (by decide), zero_sub]
    have hneg := F.neg 2 1 (by decide)
    linarith [mul_neg_of_pos_of_neg hA hneg, mul_neg_of_pos_of_neg hB hneg]
  by_cases h3 : 0 < ⟪F.N 3, V012 x⟫
  · by_cases h8 : 0 < ⟪F.N 8, V012 x⟫
    · by_cases h6 : 0 < ⟪F.N 6, V012 x⟫
      · exact hL (Minimality.FootView012f.m31TriRupert_proof F hO h3 h4 h6 h7 h8)
      · have h6le : ⟪F.N 6, V012 x⟫ ≤ 0 := le_of_not_gt h6
        have hN6pos : 0 < ⟪F.N 6, F.N 6⟫ := real_inner_self_pos.mpr fun h0 => by
          have hsub := F.inner_sub 6 1 2
          rw [h0, inner_zero_left] at hsub
          linarith [F.neg 6 1 (by decide), F.zero 6 2 (by decide)]
        refine facetCell_pert F hFC 6 (-V012 x) (F.N 6) ?_ ?_
        · rw [inner_neg_right]
          rcases lt_or_eq_of_le h6le with hlt | heq
          · exact Or.inl (neg_pos.mpr hlt)
          · exact Or.inr ⟨by rw [heq, neg_zero], hN6pos⟩
        · intro s hs
          fin_cases s <;> simp_all [Minimality.T24.Z0.nb]
    · have h8le : ⟪F.N 8, V012 x⟫ ≤ 0 := le_of_not_gt h8
      have hN8pos : 0 < ⟪F.N 8, F.N 8⟫ := real_inner_self_pos.mpr fun h0 => by
        have hsub := F.inner_sub 8 1 3
        rw [h0, inner_zero_left] at hsub
        linarith [F.neg 8 1 (by decide), F.zero 8 3 (by decide)]
      refine facetCell_pert F hFC 8 (-V012 x) (F.N 8) ?_ ?_
      · rw [inner_neg_right]
        rcases lt_or_eq_of_le h8le with hlt | heq
        · exact Or.inl (neg_pos.mpr hlt)
        · exact Or.inr ⟨by rw [heq, neg_zero], hN8pos⟩
      · intro s hs
        fin_cases s <;> simp_all [Minimality.T24.Z0.nb]
  · have h3le : ⟪F.N 3, V012 x⟫ ≤ 0 := le_of_not_gt h3
    by_cases h8 : 0 < ⟪F.N 8, V012 x⟫
    · by_cases h6 : 0 < ⟪F.N 6, V012 x⟫
      · have hN3pos : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.mpr fun h0 => by
          have hsub := F.inner_sub 3 1 0
          rw [h0, inner_zero_left] at hsub
          linarith [F.neg 3 1 (by decide), F.zero 3 0 (by decide)]
        refine facetCell_pert F hFC 3 (-V012 x) (F.N 3) ?_ ?_
        · rw [inner_neg_right]
          rcases lt_or_eq_of_le h3le with hlt | heq
          · exact Or.inl (neg_pos.mpr hlt)
          · exact Or.inr ⟨by rw [heq, neg_zero], hN3pos⟩
        · intro s hs
          fin_cases s <;> simp_all [Minimality.T24.Z0.nb]
      · have h6le : ⟪F.N 6, V012 x⟫ ≤ 0 := le_of_not_gt h6
        rcases lt_or_eq_of_le h6le with h6lt | h6eq
        · rcases lt_or_eq_of_le h3le with h3lt | h3eq
          · have h0V : ⟪F.N 0, V012 x⟫ = 0 := by
              rw [V012_eq x, inner_add_right, real_inner_smul_right, real_inner_smul_right,
                F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide),
                F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide)]
              ring
            have hN0pos : 0 < ⟪F.N 0, F.N 0⟫ := real_inner_self_pos.mpr fun h0 => by
              have hsub := F.inner_sub 0 6 0
              rw [h0, inner_zero_left] at hsub
              linarith [F.neg 0 6 (by decide), F.zero 0 0 (by decide)]
            refine facetCell_pert F hFC 2 (V012 x) (-F.N 0) (Or.inl h2V) ?_
            intro s hs
            fin_cases s <;> first
              | exact absurd hs (by decide)
              | exact Or.inr ⟨h0V.le, by rw [inner_neg_right, neg_lt_zero]; exact hN0pos⟩
              | exact Or.inl h3lt
              | exact Or.inl h6lt
          · have hw0 : ⟪F.N 0, x 6 - x 0⟫ < 0 := by
              rw [F.inner_sub, F.zero 0 0 (by decide), sub_zero]
              exact F.neg 0 6 (by decide)
            have hw3 : ⟪F.N 3, x 6 - x 0⟫ < 0 := by
              rw [F.inner_sub, F.zero 3 0 (by decide), sub_zero]
              exact F.neg 3 6 (by decide)
            have h0V : ⟪F.N 0, V012 x⟫ = 0 := by
              rw [V012_eq x, inner_add_right, real_inner_smul_right, real_inner_smul_right,
                F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide),
                F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide)]
              ring
            refine facetCell_pert F hFC 2 (V012 x) (x 6 - x 0) (Or.inl h2V) ?_
            intro s hs
            fin_cases s <;> first
              | exact absurd hs (by decide)
              | exact Or.inr ⟨h0V.le, hw0⟩
              | exact Or.inr ⟨h3eq.le, hw3⟩
              | exact Or.inl h6lt
        · have hw3 : 0 < ⟪F.N 3, x 0 - x 2⟫ := by
            rw [F.inner_sub, F.zero 3 0 (by decide), zero_sub]
            exact neg_pos.mpr (F.neg 3 2 (by decide))
          have hw6 : ⟪F.N 6, x 0 - x 2⟫ < 0 := by
            rw [F.inner_sub, F.zero 6 2 (by decide), sub_zero]
            exact F.neg 6 0 (by decide)
          refine facetCell_pert F hFC 3 (-V012 x) (x 0 - x 2) ?_ ?_
          · rw [inner_neg_right]
            rcases lt_or_eq_of_le h3le with hlt | heq
            · exact Or.inl (neg_pos.mpr hlt)
            · exact Or.inr ⟨by rw [heq, neg_zero], hw3⟩
          · intro s hs
            fin_cases s <;> dsimp only at hs ⊢ <;> (try exact absurd hs (by decide))
            · exact Or.inl (by rw [inner_neg_right]; exact neg_lt_zero.mpr h2V)
            · exact Or.inl (by rw [inner_neg_right]; exact neg_lt_zero.mpr h4)
            · exact Or.inr ⟨by change ⟪F.N 6, -V012 x⟫ ≤ 0; rw [inner_neg_right, h6eq, neg_zero], hw6⟩
            · exact Or.inl (by rw [inner_neg_right]; exact neg_lt_zero.mpr h8)
    · have h8le : ⟪F.N 8, V012 x⟫ ≤ 0 := le_of_not_gt h8
      have hw3 : ⟪F.N 3, x 1 - x 3⟫ < 0 := by
        rw [F.inner_sub, F.zero 3 3 (by decide), sub_zero]
        exact F.neg 3 1 (by decide)
      have hw8 : ⟪F.N 8, x 1 - x 3⟫ < 0 := by
        rw [F.inner_sub, F.zero 8 3 (by decide), sub_zero]
        exact F.neg 8 1 (by decide)
      refine facetCell_pert F hFC 4 (V012 x) (x 1 - x 3) (Or.inl h4) ?_
      intro s hs
      fin_cases s <;> first
        | exact absurd hs (by decide)
        | exact Or.inl h1V
        | exact Or.inr ⟨h3le, hw3⟩
        | exact Or.inr ⟨h8le, hw8⟩

/-- **Glue `[G0a]` `(U,U)` exclusion:** on `CoreRestDomain` (with `¬ FacetCellF (sym24 F)`),
neither `(x, F)` nor `(x ∘ pi24, sym24 F)` lies in the strict `(U,U)` quadrant. -/
@[expose] public def ChainGlueG0a : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    ¬ (0 < ⟪F.N 4, V012 x⟫ ∧ 0 < ⟪F.N 7, V012 x⟫) ∧
    ¬ (0 < ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫)

public theorem chainGlueG0a_of_not_fc'
    {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hFC' : ¬ FacetCellF (sym24 F)) :
    ¬ (0 < ⟪F.N 4, V012 x⟫ ∧ 0 < ⟪F.N 7, V012 x⟫) ∧
    ¬ (0 < ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) :=
  ⟨g0a_not_uu F hCR.1 hCR.2.2.1 hCR.2.1.1.2.1,
   g0a_not_uu (sym24 F) ((Minimality.T24.A19.ob1_comp_pi24 x).2 hCR.1)
     (fun h => hCR.2.2.1 (lcTriAny_sym F h)) hFC'⟩

private theorem yf_pi24_4_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Yf (x ∘ pi24) 4 0 = Yf x 5 0 ∧ Yf (x ∘ pi24) 4 1 = Yf x 5 2 ∧
    Yf (x ∘ pi24) 4 2 = Yf x 5 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hE' := Minimality.T24.TailCerts.frameE_det_ne_of_fac (sym24 F)
  have h4 := frame_eq (x ∘ pi24) 1 0 2 6 hE' 4
  have h5 := frame_eq x 1 0 2 6 hE 5
  have hemb : Minimality.RimCell.emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 4) =
      Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x 5) := by
    have h4x : (x ∘ pi24) 4 = x 5 := rfl
    have h1x : (x ∘ pi24) 1 = x 1 := rfl
    rw [h4x, h1x] at h4
    exact add_left_cancel (h4.symm.trans h5)
  have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 4) =
      Matrix.mulVec (frameE x 1 0 2 6) (Yf x 5) := congrArg WithLp.ofLp hemb
  let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) 4 0, Yf (x ∘ pi24) 4 2, Yf (x ∘ pi24) 4 1]
  have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
      Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 4) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
      Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  have hzu : z = Yf x 5 := by
    have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
    have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩

/-- **A318 `[G12a]` (`016`-UP at `V025 x`):**
From `OB1 x`, `OB1 (x ∘ pi24)`, `0 < Yf x 5 2`, and `BoxR1 x F` (`⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ ≤ 0`),
`016` (`F.N 1`) is strictly UP at `V025 x`. -/
public theorem g9_016_up {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (_hO : OB1 x) (hO' : OB1 (x ∘ pi24)) (hf : 0 < Yf x 5 2)
    (hR1 : ⟪(sym24 F).N 4, V012 (x ∘ pi24)⟫ ≤ 0) :
    0 < ⟪F.N 1, V025 x⟫ := by
  obtain ⟨hA', hB', hM22', _⟩ := v012_pos_of_ob1 (sym24 F) hO'
  obtain ⟨hy0, hy1, hy2⟩ := yf_pi24_4_eq F
  have hG12a := Minimality.MuReciprocal.G12a_L_geom (sym24 F) hO' (by rw [hy1]; exact hf)
    (by linarith) (by linarith) (by linarith) hR1
  have hg00 : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := by
    simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have hg01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := by
    simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have hg02 : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := by
    simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have hg12 : Gm (x ∘ pi24) 1 2 = Gm x 1 2 := by
    simp [Gm, Minimality.CoverOB1.frameGram, pi24, real_inner_comm]
  rw [hg00, hg01, hg02, hg12, hy0, hy1, hy2] at hG12a
  have hlt : delta012 x < B025 x * o5_of x := by
    change (-Gm x 0 2) - (-Gm x 1 2) <
      (Gm x 0 0 - Gm x 0 1) * ((Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2)
    linarith
  have hN1 : ⟪F.N 1, V025 x⟫ = (-F.f 1 (x 2)) * (Yf x 5 2 * (B025 x * o5_of x - delta012 x)) := by
    rw [V025, Minimality.TailR0Cells.emb_frameE_eq, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      F.inner_sub 1 0 1, F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self,
      F.inner_sub 1 2 1, F.zero 1 1 (by decide), sub_zero,
      F.inner_sub 1 6 1, F.zero 1 6 (by decide), F.zero 1 1 (by decide), sub_self]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hN1]
  exact mul_pos (neg_pos.mpr (F.neg 1 2 (by decide))) (mul_pos hf (sub_pos.mpr hlt))

/-- **Split `[G9]` `126`-UP bridge (`A320` Flagged Extra 2):**
on `CoreRestDomain ∩ BoxL1a ∩ BoxR1a` with `LC126Fail ∨ LC126Tie`, `126` (`N 5`) is strictly UP
at both `V025 x` and `V025 (x ∘ pi24)` (`A * O5 > f * (-δ)` and `A' * O4 > b * (-δ')`).
(`016` strictly UP at both views follows unconditionally from `g9_016_up` / `MuReciprocal.G12a_L_geom`.) -/
@[expose] public def ChainGlueG9_126_N5up : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    BoxL1a x F → BoxR1a x F →
    (LC126Fail x F ∨ LC126Tie x F) →
    0 < ⟪F.N 5, V025 x⟫ ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫

/-- **Glue `[G9]` `016, 126`-UP bridge (`G12a` + `A320` Flagged Extra 2):**
on `CoreRestDomain ∩ BoxL1a ∩ BoxR1a` with `LC126Fail ∨ LC126Tie`, `016` (`N 1`) and `126` (`N 5`)
are strictly UP at both `V025 x` and `V025 (x ∘ pi24)`. -/
@[expose] public def ChainGlueG9_126up : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    BoxL1a x F → BoxR1a x F →
    (LC126Fail x F ∨ LC126Tie x F) →
    0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧
    0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫

public theorem chainGlueG9_126up_of_N5up (hN5 : ChainGlueG9_126_N5up) :
    ChainGlueG9_126up := by
  intro x F s t hCR hL1a hR1a hFail126
  have hO := hCR.1
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hs := hCR.2.2.2.2.1
  have ht := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  have H := Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3
  have hf1 : 0 < ⟪F.N 1, V025 x⟫ := g9_016_up F hO hO' H.p52 hR1a.1.1
  have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
      t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simp only [Function.comp_apply, pi24]
    change x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
    rw [hx3]; abel
  have H' := Minimality.T24.ResidueRows.facts_of_fac (sym24 F) ht hs hx3'
  have hpi : (x ∘ pi24) ∘ pi24 = x := by
    ext i; fin_cases i <;> rfl
  have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
  have hf1' : 0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ :=
    g9_016_up (sym24 F) hO' (by rw [hpi]; exact hO) H'.p52 (by rw [hsym4, hpi]; exact hL1a.1.1)
  obtain ⟨hf5, hf5'⟩ := hN5 x F s t hCR hL1a hR1a hFail126
  exact ⟨hf1, hf5, hf1', hf5'⟩

/-- **`[G10]` Residual R-I tail (`cl(L1a) ∩ cl(R1a)`):**
no `CoreRestDomain` point in `BoxL1a ∩ BoxR1a` survives `LC126`, `LC025_02`, and `LC046_06`. -/
@[expose] public def ChainTailG10 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    BoxL1a x F → BoxR1a x F →
    (LC126Fail x F ∨ LC126Tie x F) →
    (LC025Fail x F ∨ LC025Tie x F) →
    (LC025Fail (x ∘ pi24) (sym24 F) ∨ LC025Tie (x ∘ pi24) (sym24 F)) → False

/-- **`[G11]` Dominant tail (`L2 ∩ R2`):**
no `CoreRestDomain` point in `BoxL2 ∩ BoxR2` survives `LC126`. -/
@[expose] public def ChainTailG11 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    BoxL2 x F → BoxR2 x F →
    (LC126Fail x F ∨ LC126Tie x F) → False

/-- **`[G12]` Asymmetric box (`(L1 ∩ R2) ∪ (L2 ∩ R1)`):**
no `CoreRestDomain` point in `(BoxL1 ∩ BoxR2) ∪ (BoxL2 ∩ BoxR1)` survives `LC126`. -/
@[expose] public def ChainTailG12 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    ((BoxL1 x F ∧ BoxR2 x F) ∨ (BoxL2 x F ∧ BoxR1 x F)) →
    (LC126Fail x F ∨ LC126Tie x F) → False

/-- **`[G13]` `L3 / R3 / L1b / R1b` & `R-III` tail:**
no `CoreRestDomain` point in `BoxL3 ∪ BoxR3 ∪ BoxL1b ∪ BoxR1b` survives `LC012`, `LC016`, `LC126`. -/
@[expose] public def ChainTailG13 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    (BoxL3 x F ∨ BoxR3 x F ∨ BoxL1b x F ∨ BoxR1b x F) →
    (LC012Fail x F ∨ LC012Tie x F) →
    (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
    (LC126Fail x F ∨ LC126Tie x F) → False

/-! ### 3. `[G14]` Final assembly: `coreRest_of_tails` -/

/-- **A318 `[G14]` Assembly (`coreRest_of_tails`):**
From the named geometric glue/tail `Prop`s (`ChainGlueG0a`, `ChainGlueG9_126up`,
`ChainTailG10`, `ChainTailG11`, `ChainTailG12`, `ChainTailG13`), `CoreRest` holds. -/
public theorem coreRest_of_tails
    (hG9_N5up : ChainGlueG9_126_N5up)
    (hG10 : ChainTailG10) (hG11 : ChainTailG11)
    (hG12 : ChainTailG12) (hG13 : ChainTailG13) :
    CoreRest := by
  intro x F hO hH hL hF s t hs ht hx3 hCarved
  have hCR : CoreRestDomain x F s t := ⟨hO, hH, hL, hF, hs, ht, hx3, hCarved⟩
  by_cases hLex : Gen.LexAny F
  · exact Gen.lexAny_isRupert F (Minimality.H24.SAT.inj_of_fac F) hLex
  · by_cases hLex' : Gen.LexAny (sym24 F)
    · exact Gen.lexAny_isRupert F (Minimality.H24.SAT.inj_of_fac F) (lexAny_sym F hLex')
    · by_cases hFC' : FacetCellF (sym24 F)
      · refine isRupert_of_comp_pi24 ?_
        obtain ⟨tf, uf, htf, hnb⟩ := hFC'
        let fs : Fin 9 → ℝ³ →ᵃ[ℝ] ℝ := fun i =>
          { toFun := fun v => (sym24 F).f i v
            linear := (innerSL ℝ ((sym24 F).N i)).toLinearMap
            map_vadd' := fun p v => by
              have h1 := (sym24 F).hN i (v +ᵥ p) p
              simp only [vadd_eq_add, add_sub_cancel_right] at h1
              change (sym24 F).f i (v + p) = ⟪(sym24 F).N i, v⟫ + (sym24 F).f i p
              linarith }
        exact isRupert_of_facetCell24 fs
          (fun i j => ⟨(sym24 F).zero i j, (sym24 F).neg i j⟩) ⟨tf, uf, htf, hnb⟩
      · exfalso
        have hFC : ¬ FacetCellF F := hH.1.2.1
        have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
        have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
            t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
          simp only [Function.comp_apply, pi24]
          change x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
          rw [hx3]; abel
        have hFail012 : LC012Fail x F ∨ LC012Tie x F := by
          rcases lc012_or_fail_core hO hs ht hx3 hFC with h1 | h1 | h1 | h1
          · exact absurd h1 hL
          · exact absurd h1 hLex
          · exact Or.inl h1
          · exact Or.inr h1
        have hFail012' : LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F) := by
          rcases lc012_or_fail_core hO' ht hs hx3' hFC' with h1 | h1 | h1 | h1
          · exact absurd (lcTriAny_sym F h1) hL
          · exact absurd h1 hLex'
          · exact Or.inl h1
          · exact Or.inr h1
        have hFail126 : LC126Fail x F ∨ LC126Tie x F := by
          rcases lc126_or_fail_core hO hs ht hx3 with h1 | h1 | h1
          · exact absurd h1 hL
          · exact Or.inl h1
          · exact Or.inr h1
        obtain ⟨hUU, hUU'⟩ := chainGlueG0a_of_not_fc' hCR hFC'
        obtain ⟨hBoxL, hBoxR⟩ := G1_joint_box_split hUU hUU'
        rcases hBoxL with hL1 | hL2 | hL3
        · rcases hBoxR with hR1 | hR2 | hR3
          · by_cases ha : 1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 3 0 + Yf x 3 1
            · by_cases ha' : 1 < Yf (x ∘ pi24) 4 0 + Yf (x ∘ pi24) 4 1 ∧
                  1 < Yf (x ∘ pi24) 3 0 + Yf (x ∘ pi24) 3 1
              · have hL1a : BoxL1a x F := ⟨hL1, ha⟩
                have hR1a : BoxR1a x F := ⟨hR1, ha'⟩
                obtain ⟨hf1, hf5, hf1', hf5'⟩ :=
                  chainGlueG9_126up_of_N5up hG9_N5up x F s t hCR hL1a hR1a hFail126
                have hFail025 : LC025Fail x F ∨ LC025Tie x F := by
                  rcases G0c_lc025_or_fail hO hs ht hx3 hFC hf1 hf5 with h1 | h1 | h1 | h1
                  · exact absurd h1 hL
                  · exact absurd h1 hLex
                  · exact Or.inl h1
                  · exact Or.inr h1
                have hFail046 : LC025Fail (x ∘ pi24) (sym24 F) ∨ LC025Tie (x ∘ pi24) (sym24 F) := by
                  rcases G0c_lc046_or_fail hO' hs ht hx3 hFC' hf1' hf5' with h1 | h1 | h1 | h1
                  · exact absurd (lcTriAny_sym F h1) hL
                  · exact absurd h1 hLex'
                  · exact Or.inl h1
                  · exact Or.inr h1
                exact hG10 x F s t hCR hL1a hR1a hFail126 hFail025 hFail046
              · exact hG13 x F s t hCR (Or.inr (Or.inr (Or.inr ⟨hR1, ha'⟩))) hFail012 hFail012' hFail126
            · exact hG13 x F s t hCR (Or.inr (Or.inr (Or.inl ⟨hL1, ha⟩))) hFail012 hFail012' hFail126
          · exact hG12 x F s t hCR (Or.inl ⟨hL1, hR2⟩) hFail126
          · exact hG13 x F s t hCR (Or.inr (Or.inl hR3)) hFail012 hFail012' hFail126
        · rcases hBoxR with hR1 | hR2 | hR3
          · exact hG12 x F s t hCR (Or.inr ⟨hL2, hR1⟩) hFail126
          · exact hG11 x F s t hCR hL2 hR2 hFail126
          · exact hG13 x F s t hCR (Or.inr (Or.inl hR3)) hFail012 hFail012' hFail126
        · exact hG13 x F s t hCR (Or.inl hL3) hFail012 hFail012' hFail126

end Minimality.ChainAssembly
