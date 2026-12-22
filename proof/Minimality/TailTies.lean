module

public import Minimality.TailK1cTies
public import Minimality.Type24C3One
public import Minimality.TailSplit
public import Minimality.TailK2Facts
public import Minimality.TailK2Wire
public import Minimality.RowC01234N
public import Minimality.TailLamPos
public import Minimality.TailRowsC
public import Minimality.TailK1aClose
public import Minimality.SeamT1Pos
public import Minimality.HeadLeafR
public import Minimality.RDispatch24
public import Minimality.Type24Regions
public import Minimality.TailK2Closed
public import Minimality.TailLam2Neg
public import Minimality.TailClassALits
public import Minimality.HeadOpen
public import Minimality.TailAssembly

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Minimality.TailTies

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.TailK1Facts Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.TailK2Facts Minimality.TailK2Close Minimality.TailK2Close2 Minimality.TailSplit
  Minimality.TailWire Minimality.T24.TailCerts Minimality.TailFlipFacet Minimality.TailRowsC
  Minimality.MidAssembly Minimality.TailK2Wire
  Minimality.TailK1cClose Minimality.T24.M4 Minimality.K02General Minimality.EdgeTieBridge
  Minimality.SeamRowK02 Minimality.TailK1aClose Minimality.TailClassA Minimality.TailClassALits
  Minimality.TailK1cTies Minimality.SeamT1Pos Minimality.TailAssembly Minimality.T24.Corner Minimality.TailK2Final Minimality.TailK2Closed Minimality.TailK2Close2

/-! ### (A) `r = 1`: closed off the `w63` ties by `c3eq1_closed` and `¬ LexAny` -/

theorem obl_eq_one_of_N0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h : ⟪F.N 0, x 3 - x 6⟫ = 0) : oblX6 x 3 = 1 := by
  have ev3 := fac_eval F 0 3
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at ev3
  have hid : ⟪F.N 0, x 3 - x 6⟫ = (1 - oblX6 x 3) * (-F.f 0 (x 6)) := by
    rw [F.inner_sub, ev3]; ring
  have hpos : 0 < -F.f 0 (x 6) := neg_pos.mpr (F.neg 0 6 (by decide))
  rw [hid] at h
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · linarith

/-- A tie of the depths `⟪x i, x 3 - x 6⟫` on `{0, 1, 2, 3, 4, 6}`. -/
def W63Tie (x : Fin 7 → ℝ³) : Prop :=
  ∃ i ∈ ({0, 1, 2, 3, 4, 6} : Finset (Fin 7)), ∃ j ∈ ({0, 1, 2, 3, 4, 6} : Finset (Fin 7)),
    i ≠ j ∧ ⟪x i, x 3 - x 6⟫ = ⟪x j, x 3 - x 6⟫

/-- `TailFacetTieOpen` with a `w63` depth tie as extra hypothesis. -/
def TailFacetTieW63Open : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ = 0 → W63Tie x →
      IsRupert (univ.image x)

theorem tailFacetTie_of (h : TailFacetTieW63Open) : TailFacetTieOpen := by
  intro x F s t hdom hT h0
  by_cases hw : W63Tie x
  · exact h x F s t hdom hT h0 hw
  · exfalso
    have hH : Hole24 x F := hdom.2.1
    have hnl : ¬ Gen.LexAny F := hH.1.2.2.2.1
    exact hnl (Minimality.T24.A20.c3eq1_closed F hH.1.1 (obl_eq_one_of_N0 F h0)
      (fun i hi j hj hij he => hw ⟨i, hi, j, hj, hij, he⟩))

/-! ### (B) `D = 0`, `a < p`: class A with a first-order tie tilt -/

theorem pAj0_of0 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hr1 : Y 3 2 < 1)
    (hnD : Y 4 0 * (1 - Y 3 2) - Y 3 0 * (1 - Y 4 2) ≤ 0) :
    cr36 (Y 3 - Y 6) (Y 4 - Y 3) (Y 0 - Y 2) < 0 := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have d0 : 0 < dD Y 0 := H.d0
  have d1 : 0 < dD Y 1 := H.d1
  have d4 : 0 < dD Y 4 := H.d4
  have key : dD Y 1 * (-cr36 (Y 3 - Y 6) (Y 4 - Y 3) (Y 0 - Y 2)) =
      dD Y 0 * (-(Y 4 0 * (1 - Y 3 2) - Y 3 0 * (1 - Y 4 2))) + dD Y 4 * (1 - Y 3 2) := by chkA
  have : 0 < dD Y 1 * (-cr36 (Y 3 - Y 6) (Y 4 - Y 3) (Y 0 - Y 2)) := by
    rw [key]; nlinarith [mul_nonneg d0.le (neg_nonneg.2 hnD), mul_pos d4 (sub_pos.2 hr1)]
  have := pos_of_mul_pos_right this d1.le
  linarith

theorem pBj1_of0 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hA4 : 1 < Y 4 0 + Y 4 2)
    (hr1 : Y 3 2 < 1) (hnD : Y 4 0 * (1 - Y 3 2) - Y 3 0 * (1 - Y 4 2) ≤ 0) :
    cr36 (Y 3 - Y 6) (Y 0 - Y 4) (Y 1 - Y 2) < 0 := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  have d1 : 0 < dD Y 1 := H.d1
  have key : Y 4 0 * (-cr36 (Y 3 - Y 6) (Y 0 - Y 4) (Y 1 - Y 2)) =
      Y 4 2 * (-(Y 4 0 * (1 - Y 3 2) - Y 3 0 * (1 - Y 4 2)))
      + Y 4 0 * (Y 4 0 + Y 4 2 - 1) * (1 - Y 3 2) + (Y 4 0 + Y 4 2 - 1) * Y 4 2 * dD Y 1 := by chkA
  have hac : 0 < Y 4 0 + Y 4 2 - 1 := by linarith
  have : 0 < Y 4 0 * (-cr36 (Y 3 - Y 6) (Y 0 - Y 4) (Y 1 - Y 2)) := by
    rw [key]
    nlinarith [mul_nonneg H.p42.le (neg_nonneg.2 hnD), mul_pos (mul_pos H.p40 hac) (sub_pos.2 hr1),
      mul_pos (mul_pos hac H.p42) d1]
  have := pos_of_mul_pos_right this H.p40.le
  linarith

theorem pAj1_id {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    cr36 (Y 3 - Y 6) (Y 4 - Y 3) (Y 1 - Y 2) = Y 4 0 * (1 - Y 3 2) - Y 3 0 * (1 - Y 4 2) := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  chkA

theorem pAfo_id {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    cr36 (Y 1 - Y 6) (Y 4 - Y 3) (Y 1 - Y 2) = Y 4 0 - Y 3 0 := by
  obtain ⟨e30, e31, e32⟩ := e3_of H
  chkA

/-- Class A with `D <= 0`. -/
structure ClassA0 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop where
  facing0 : 0 < ⟪F.N 0, x 3 - x 6⟫
  hD : Dcls x ≤ 0

theorem classALits_of0 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hA : ClassA0 x F) (hL : 0 ≤ LamD (Yf x)) : ClassALits (Yf x) := by
  have H : Facts (Yf x) s t := C.facts
  have hr1 : Yf x 3 2 < 1 := (facA_iff F).1 hA.facing0
  have hnD : Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) ≤ 0 := by
    have := hA.hD; rwa [Dcls_eq H] at this
  have hg : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) < 0 := by
    have := C.hg; rwa [Minimality.SeamRoute3.gdet_eq F C.hs C.ht C.hx3] at this
  have hq1 := C.hq1
  have k4 := k4_pos H hq1 hL
  have k5 := h5_pos H hq1 hr1
  have kc := hc_pos H hq1 hr1
  exact
    { hXi := hXi_of H hq1
      hLam := hLam_of H hL
      hOm1 := hOm1_of H hq1 hL
      hDel := hDel_of H hq1 hr1 hg
      h4 := by linarith
      h5 := by linarith
      hc := by linarith
      hN := hN_of H hg
      pA0 := pA0_of H
      pAj0 := pAj0_of0 H hr1 hnD
      pB0 := pB0_of H
      pBj1 := pBj1_of0 H C.hA4 hr1 hnD
      pBj3 := pBj3_of H hq1 hL }

theorem isRupert_tailA0 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hA : ClassA0 x F) (hap : Yf x 4 0 < Yf x 3 0)
    (L : ClassALits (Yf x)) :
    IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := C.facts
  have hx := EdgeViewLink.inj_of_fac24 F
  have hr1 : Yf x 3 2 < 1 := (facA_iff F).1 hA.facing0
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32, C.hq1]
  have hWDG := hWDG_of H L
  have hd5 := hd5_of C hr1
  have hc2 := hf2_of_r C hr1
  have hwB : wBv (Yf x) ≠ 0 := fun h => by
    have := congrFun h 0
    simp [wBv] at this; linarith [H.p30]
  have hu0 : Yf x 3 - Yf x 6 ≠ 0 := fun h => by
    have := congrFun h 0
    simp [H.hY6] at this; linarith [H.p30]
  by_contra hnot
  obtain ⟨E, hEp, hG, hnotE⟩ : ∃ E : Matrix (Fin 3) (Fin 3) ℝ, 0 < E.det ∧
      Eᵀ * E = (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 ∧
      ¬ IsRupert ((Finset.univ.image (Yf x)).image (emb E)) := by
    by_contra hcon
    push Not at hcon
    exact hnot (isRupert_of_frame x 1 0 2 6 hE hcon)
  have rK := k02_gen_of_not_rupert H L.hDel hWDG hW L.h4 L.h5 L.hc E hEp hnotE
  have rP := Minimality.LamZeroRows.pstar36_ge_of_not_rupert H hW C.hq1 L.hXi L.hLam L.hOm1 E hEp hnotE
  have r5 := Minimality.TailRowsC.row5A_x01_of_not_rupert H hr1 hd5 L.hN E hEp hnotE
  rw [hG, ← Gm_eq] at rK rP r5
  have hGs := Gm_symm x
  have o01 : Gm x 0 1 ≤ 0 := C.hGo 0 1 (by decide)
  have o12 : Gm x 1 2 ≤ 0 := C.hGo 1 2 (by decide)
  have hpd : 0 < ((Gm x) *ᵥ wBv (Yf x)) ⬝ᵥ wBv (Yf x) := Gm_pd hE _ hwB
  have hu : 0 < ((Gm x) *ᵥ (Yf x 3 - Yf x 6)) ⬝ᵥ (Yf x 3 - Yf x 6) := Gm_pd hE _ hu0
  have T02 := z02_pos H (Gm x) hGs C.hq1 hr1 hWDG rK rP hpd o01 o12
  have T23 := z23_pos H (Gm x) C.hq1 rP hu
  have f02 : 0 < ⟪x 2 - x 0, x 3 - x 6⟫ := by
    rw [inner_u hE, dot_symm (Gm x) hGs]; exact T02
  have f01 : 0 ≤ ⟪x 0 - x 1, x 3 - x 6⟫ := by
    rw [inner_u hE, dot_symm (Gm x) hGs]; exact r5
  have f12 : 0 < ⟪x 2 - x 1, x 3 - x 6⟫ := by
    have : x 2 - x 1 = (x 2 - x 0) + (x 0 - x 1) := by abel
    rw [this, inner_add_left]; linarith
  have f23 : 0 < ⟪x 3 - x 2, x 3 - x 6⟫ := by
    rw [inner_u hE]; exact T23
  have y1 : cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 1 - Yf x 2) ≤ 0 := by
    rw [pAj1_id H]
    have := hA.hD; rwa [Dcls_eq H] at this
  refine hnot (close36' F hx hA.facing0 hc2
    ({TailK1cClose.mkJ 3 2, TailK1cClose.mkJ 4 2} : Set (EdgeInst 9 7 s0x_S24))
    (Set.toFinite _) ?_ ?_ (hcov_of_core3 (x := x) (x 3 - x 6) _ core_A f02 f12 f23))
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl <;> exact ⟨_, _, rfl⟩
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    have pA0 := L.pA0
    have pAj0 := L.pAj0
    have pB0 := L.pB0
    have pBj1 := L.pBj1
    have pBj3 := L.pBj3
    rcases hI with rfl | rfl
    · refine pp36_fo hE 3 2 ?_ ?_
      · show 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 2 - Yf x 3)
        exact pA0
      · intro j hj
        rcases zc5_36 j with rfl | rfl | rfl | rfl | rfl
        · left
          show cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 0 - Yf x 2) < 0
          exact pAj0
        · show cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 1 - Yf x 2) < 0 ∨
            (cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 1 - Yf x 2) = 0 ∧
              cr36 (Yf x 1 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 1 - Yf x 2) *
                cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 2 - Yf x 3) < 0)
          rcases y1.lt_or_eq with h | h
          · exact Or.inl h
          · refine Or.inr ⟨h, ?_⟩
            rw [pAfo_id H]
            exact mul_neg_of_neg_of_pos (by linarith) pA0
        · exact absurd rfl hj
        · left
          show cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 3 - Yf x 2) < 0
          simp only [cr36, Pi.sub_apply] at pA0 ⊢
          linarith
        · left
          show cr36 (Yf x 3 - Yf x 6) (Yf x 4 - Yf x 3) (Yf x 4 - Yf x 2) < 0
          simp only [cr36, Pi.sub_apply] at pA0 ⊢
          linarith
    · refine parPairFO_of_parPairAt ?_ _
      refine pp36_gen hE 4 2 ?_ ?_
      · show 0 < cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 2 - Yf x 4)
        exact pB0
      · intro j hj
        rcases zc5_36 j with rfl | rfl | rfl | rfl | rfl
        · show cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 0 - Yf x 2) < 0
          simp only [cr36, Pi.sub_apply] at pB0 ⊢
          linarith
        · exact pBj1
        · exact absurd rfl hj
        · exact pBj3
        · show cr36 (Yf x 3 - Yf x 6) (Yf x 0 - Yf x 4) (Yf x 4 - Yf x 2) < 0
          simp only [cr36, Pi.sub_apply] at pB0 ⊢
          linarith

theorem isRupert_tailA0' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hA : ClassA0 x F) (hap : Yf x 4 0 < Yf x 3 0)
    (hL : 0 ≤ LamD (Yf x)) : IsRupert (Finset.univ.image x) :=
  isRupert_tailA0 C hA hap (classALits_of0 C hA hL)

/-! ### (C) `D = 0`, `p < a`: the class C K2 closer with `0 <= D` -/

/-- Class C with `D >= 0`. -/
structure ClassC0 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop where
  facing0 : 0 < ⟪F.N 0, x 3 - x 6⟫
  hD : 0 ≤ Dcls x

theorem tailK2_pa0 (a p r c : ℝ) (hD : 0 ≤ a * (1 - r) - p * (1 - c)) (hA : 0 < r * a - p * c) :
    p < a := by
  have := tailK2_pa_id a p r c; linarith

theorem tailK2_sum0 (a p r c : ℝ) (hD : 0 ≤ a * (1 - r) - p * (1 - c)) (hA : 0 < r * a - p * c)
    (ha : 0 < a) (hc : 0 < c) (hk : 0 < a + c - 1) : p + r < a + c := by
  have h := tailK2_sum_id a p r c
  have h1 : 0 ≤ (a + c) * (a * (1 - r) - p * (1 - c)) := mul_nonneg (by linarith) hD
  have h2 : 0 < (a + c - 1) * (r * a - p * c) := mul_pos hk hA
  have h3 : 0 < a * (a + c - p - r) := by linarith
  have := (pos_iff_pos_of_mul_pos h3).1 ha
  linarith

theorem tailK2_S30 (p q r a b c : ℝ) (hp : 0 < p) (hb : 0 < b) (hk : 0 < a + c - 1)
    (hA : 0 < r * a - p * c) (hD : 0 ≤ a * (1 - r) - p * (1 - c))
    (hg : b * (p + r) - (a + c - 1) * (q - 1) < 0)
    (hb3 : 0 < q * (a + c - 1) - b * (p + r - 1)) :
    0 < a * (q - 1) + p * (1 - b) := by
  have h := tailK2_S3_id p q r a b c
  have h1 : 0 < b * (r * a - p * c) := mul_pos hb hA
  have h2 : 0 < p * (q * (a + c - 1) - b * (p + r - 1)) := mul_pos hp hb3
  have h3 : 0 < (-(b * (p + r) - (a + c - 1) * (q - 1))) *
      ((r * a - p * c) + (a * (1 - r) - p * (1 - c))) := mul_pos (by linarith) (by linarith)
  have h4 : 0 < (a + c - 1) * (a * (q - 1) + p * (1 - b)) := by linarith
  exact (pos_iff_pos_of_mul_pos h4).1 hk

theorem isRupert_tailK20' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hf6 : 0 < ⟪F.N 6, x 0 - x 6⟫)
    (hOB : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hq1 : 1 < Yf x 3 1) (hr1 : Yf x 3 2 < 1)
    (hbq : Yf x 4 1 < Yf x 3 1)
    (hA4 : 0 < Yf x 4 0 + Yf x 4 2 - 1)
    (hgdet : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det < 0)
    (hD : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2))
    (hA : 0 < Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2)
    (hR5 : 0 ≤ ((Gm x) *ᵥ (Yf x 0 - Yf x 1)) ⬝ᵥ (Yf x 3 - Yf x 6))
    (hR4 : 0 ≤ ((Gm x) *ᵥ (Yf x 0 - Yf x 6)) ⬝ᵥ
      ![Yf x 3 0 * (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1),
        Yf x 4 1 * (Yf x 3 0 + (Yf x 3 1 + Yf x 3 2 - 1)),
        (Yf x 3 1 + Yf x 3 2 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 3 0 * Yf x 4 1])
    (hT : 0 ≤ ((Gm x) *ᵥ ![0, Yf x 4 0 - Yf x 3 0 - (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0),
        Yf x 4 2 * Yf x 3 0 - Yf x 4 0 * Yf x 3 2]) ⬝ᵥ (Yf x 0 - Yf x 6)) :
    IsRupert (Finset.univ.image x) := by
  have hE := Minimality.MidG0SeamS.frameE_det_ne F
  have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
  have hx := EdgeViewLink.inj_of_fac24 F
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32]
  have hg' : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) < 0 := by
    have e : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det =
        Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
      simp; ring
    linarith
  have hb3' : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) - Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) < 0 := by
    have e : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 0]).det =
        Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) - Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]
      simp; ring
    have := H.b3
    linarith
  have hOB02 : (Gm x) 0 2 ≤ 0 := by simpa [Gm] using hOB 0 2 (by decide)
  have hOB12 : (Gm x) 1 2 ≤ 0 := by simpa [Gm] using hOB 1 2 (by decide)
  have hpd : 0 < ((Gm x) *ᵥ ![Yf x 3 0, 0, Yf x 3 1 + Yf x 3 2 - 1]) ⬝ᵥ
      ![Yf x 3 0, 0, Yf x 3 1 + Yf x 3 2 - 1] := by
    refine Gm_pd hE _ fun h => ?_
    have := congrFun h 2
    simp at this; linarith
  have hu : 0 < ((Gm x) *ᵥ (Yf x 0 - Yf x 6)) ⬝ᵥ (Yf x 0 - Yf x 6) := by
    refine Gm_pd hE _ fun h => ?_
    have := congrFun h 0
    simp [H.hY0, H.hY6] at this
  have hpa : Yf x 3 0 < Yf x 4 0 := tailK2_pa0 _ _ _ _ hD hA
  have hsum : Yf x 3 0 + Yf x 3 2 < Yf x 4 0 + Yf x 4 2 :=
    tailK2_sum0 _ _ _ _ hD hA H.p40 H.p42 hA4
  have f1 := tailK2_f1'_x H (Gm x) (Gm_symm x) hW hq1 hr1 hA4 hg' hOB02 hOB12 hR4 hR5 hpd
  have f2 := tailK2_f2_x H (Gm x) (Gm_symm x) hW hgdet hA4 hpa hR4 hT hu
  have f0 := tailK2_f0 (x := x) (fun h => absurd (hx h) (by decide))
    (by simpa [Gm] using hOB02)
  exact isRupert_tailK2_facts F hs ht hx3 hf6
    ⟨hq1, hbq, hsum, hA4, hg', hb3'⟩ ((z_lt_iff H hE 2 3).2 f1) ((z_lt_iff H hE 3 4).2 f2) f0

theorem tailK2_rupert0 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC0 x F) (hK : CellK2 x)
    (hbq : Yf x 4 1 < Yf x 3 1)
    (hN : 0 ≤ (Yf x 3 1 - 1) * (Yf x 4 2 - Yf x 3 2) - Yf x 3 2 * (Yf x 4 1 - Yf x 3 1))
    (hQq : 0 < (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) -
      t * ((Yf x 4 0 - 1) * (Yf x 5 1 + Yf x 5 2) - (Yf x 5 0 - 1) * (Yf x 4 1 + Yf x 4 2))) :
    IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := C.facts
  have hr1 := (facA_iff F).1 hC.facing0
  have hD : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
    have := hC.hD; rwa [Dcls_eq H] at this
  have hA : 0 < Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2 := by
    have := hK.hA; rwa [Acell_eq H] at this
  have hA4 : 0 < Yf x 4 0 + Yf x 4 2 - 1 := by linarith [C.hA4]
  have hf6 := hf6_of_K2 F C.hs C.ht C.hx3 hK
  have hgdet : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det < 0 := C.hg
  have hpa : Yf x 3 0 ≤ Yf x 4 0 := (tailK2_pa0 _ _ _ _ hD hA).le
  have hb3 : 0 < Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) := by
    have := H.b3
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6] at this
    simp at this; nlinarith
  have hg' : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) < 0 := by
    have e : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det =
        Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
      simp; ring
    linarith [hgdet]
  have hS3 := tailK2_S30 _ _ _ _ _ _ H.p30 H.p41 hA4 hA hD hg' hb3
  have hd5 : 0 < dD (Yf x) 0 - dD (Yf x) 4 + eD (Yf x) 0 := by
    rw [hd5_eq H]
    have hP : 0 < Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p30, C.hq1, H.p32]
    have h1 : 0 < Yf x 4 1 * (1 - Yf x 3 2) := mul_pos H.p41 (by linarith)
    have h2 : 0 < (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) * Yf x 4 2 := mul_pos hP H.p42
    have h3 : 0 < (1 - Yf x 3 2) * (Yf x 4 0 + Yf x 4 2 - 1) := mul_pos (by linarith) hA4
    linarith
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32, C.hq1]
  by_contra hnot
  obtain ⟨E, hEp, hG, hnotE⟩ : ∃ E : Matrix (Fin 3) (Fin 3) ℝ, 0 < E.det ∧
      Eᵀ * E = (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 ∧
      ¬ IsRupert ((Finset.univ.image (Yf x)).image (emb E)) := by
    by_contra hcon
    push Not at hcon
    exact hnot (isRupert_of_frame x 1 0 2 6 hE hcon)
  have r5 := Minimality.TailRowsC.row5A_x01_of_not_rupert H hr1 hd5 hN E hEp hnotE
  have r4 := Minimality.TailLamPos.r4_of_not_rupert_of_Q H hW hgdet hQq E hEp hnotE
  have rT := Minimality.TailRow12346.t12346_of_not_rupert H hgdet hA4 hK.hC1 hpa
    (by linarith) (by linarith) E hEp hnotE
  rw [hG, ← Gm_eq] at r5 r4 rT
  exact hnot (isRupert_tailK20' F C.hs C.ht C.hx3 hf6 C.hGo C.hq1 hr1 hbq hA4 hgdet hD hA r5 r4 rT)

theorem lam_neg_of_bq0 {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hb : Yf x 4 1 = Yf x 3 1) (hq : 1 < Yf x 3 1)
    (hD : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2))
    (hA : 0 < Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2) : LamF x < 0 := by
  have h3 : Yf x 3 = s • (Yf x 4 - Yf x 0) + t • (Yf x 5 - Yf x 0) + Yf x 0 :=
    eq_add_of_sub_eq H.hx3
  have key : t * LamF x =
      (Yf x 3 0 - 1) * Yf x 4 1 * (Yf x 3 1 + Yf x 3 2 - 1)
        - Yf x 3 1 * (Yf x 4 0 - 1) * (Yf x 3 1 + Yf x 3 2 - 1)
        + Yf x 3 1 * Yf x 4 2 * Yf x 3 0 - Yf x 3 2 * Yf x 4 1 * Yf x 3 0 := by
    unfold LamF
    have e : t * (Matrix.of ![Yf x 5 - Yf x 0, Yf x 4 - Yf x 0,
        ![Yf x 3 0, 0, Yf x 3 1 + Yf x 3 2 - 1]]).det =
        (Matrix.of ![Yf x 3 - Yf x 0, Yf x 4 - Yf x 0,
        ![Yf x 3 0, 0, Yf x 3 1 + Yf x 3 2 - 1]]).det := by
      rw [h3]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, H.hY0]
      simp; ring
    rw [e]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0]
    simp
  rw [hb] at key
  have hneg : t * LamF x < 0 := by
    rw [key]
    set p := Yf x 3 0
    set q := Yf x 3 1
    set r := Yf x 3 2
    set a := Yf x 4 0
    set c := Yf x 4 2
    have hid : (p - 1) * q * (q + r - 1) - q * (a - 1) * (q + r - 1) + q * c * p - r * q * p =
        -(q * (((a * (1 - r) - p * (1 - c)) + (r * a - p * c)) * (q - 1) + (r * a - p * c))) := by
      ring
    rw [hid]
    have : 0 < q * (((a * (1 - r) - p * (1 - c)) + (r * a - p * c)) * (q - 1) + (r * a - p * c)) := by
      have hq0 : 0 < q := by linarith
      positivity
    linarith
  by_contra hge
  push Not at hge
  nlinarith [H.ht]

theorem hbq_of_lam0 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC0 x F) (hK : CellK2 x) (hLam : 0 ≤ LamF x) :
    Yf x 4 1 < Yf x 3 1 := by
  have H : Facts (Yf x) s t := C.facts
  have hle := bq_le_of_not_facetCell F C.hnf
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    have hD : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
      have := hC.hD; rwa [Dcls_eq H] at this
    have hA : 0 < Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2 := by
      have := hK.hA; rwa [Acell_eq H] at this
    have := lam_neg_of_bq0 H h C.hq1 hD hA
    linarith

theorem tailK2_lampos0 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC0 x F) (hK : CellK2 x) (hLam : 0 ≤ LamF x)
    (hN : 0 ≤ (Yf x 3 1 - 1) * (Yf x 4 2 - Yf x 3 2) - Yf x 3 2 * (Yf x 4 1 - Yf x 3 1)) :
    IsRupert (Finset.univ.image x) :=
  tailK2_rupert0 C hC hK (hbq_of_lam0 C hC hK hLam) hN (qq_pos_of_lam_nonneg C.facts hLam)

theorem tailK2_lamneg0 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC0 x F) (hK : CellK2 x) (hLam : LamF x < 0)
    (hmw : MW x) (hEO : LamF x < 0 → EORows x) :
    IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := C.facts
  have hD : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
    have := hC.hD; rwa [Dcls_eq H] at this
  have hA : 0 < Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2 := by
    have := hK.hA; rwa [Acell_eq H] at this
  have hA4 : 0 < Yf x 4 0 + Yf x 4 2 - 1 := by linarith [C.hA4]
  have hgdet : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det < 0 := C.hg
  have hpa : Yf x 3 0 ≤ Yf x 4 0 := (tailK2_pa0 _ _ _ _ hD hA).le
  have hb3 : 0 < Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) := by
    have := H.b3
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6] at this
    simp at this; nlinarith
  have hg' : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) < 0 := by
    have e : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det =
        Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
      simp; ring
    linarith [hgdet]
  have hS3 := tailK2_S30 _ _ _ _ _ _ H.p30 H.p41 hA4 hA hD hg' hb3
  by_contra hnot
  obtain ⟨E, hEp, hG, hnotE⟩ : ∃ E : Matrix (Fin 3) (Fin 3) ℝ, 0 < E.det ∧
      Eᵀ * E = (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 ∧
      ¬ IsRupert ((Finset.univ.image (Yf x)).image (emb E)) := by
    by_contra hcon
    push Not at hcon
    exact hnot (isRupert_of_frame x 1 0 2 6 hE hcon)
  have rT := Minimality.TailRow12346.t12346_of_not_rupert H hgdet hA4 hK.hC1 hpa
    (by linarith) (by linarith) E hEp hnotE
  obtain ⟨e4, e5⟩ := hEO hLam E hEp hnotE
  have hu0 : (Yf x 0 - Yf x 6) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [H.hY0, H.hY6] at this
  have hEu : E *ᵥ (Yf x 0 - Yf x 6) ≠ 0 := fun h =>
    hu0 (Matrix.eq_zero_of_mulVec_eq_zero hEp.ne' h)
  have hpd : 0 < ((Eᵀ * E) *ᵥ (Yf x 0 - Yf x 6)) ⬝ᵥ (Yf x 0 - Yf x 6) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have h0 : 0 ≤ (E *ᵥ (Yf x 0 - Yf x 6)) ⬝ᵥ (E *ᵥ (Yf x 0 - Yf x 6)) := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rcases h0.lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.mp h.symm) hEu
  rw [hG, ← Gm_eq] at e4 e5 rT hpd
  have hsym := Gm_symm x
  rw [sym_dot447 _ hsym] at rT
  obtain ⟨g, hg⟩ : ∃ g, g = Gm x *ᵥ (Yf x 0 - Yf x 6) := ⟨_, rfl⟩
  rw [← hg] at e4 e5 rT hpd
  have h3 : g ⬝ᵥ (Yf x 3 - Yf x 0) = 0 := by
    rw [H.hx3, dotProduct_add, dotProduct_smul, dotProduct_smul, e4, e5]; simp
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, H.hY0, H.hY6, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at e4 h3 rT hpd
  simp at e4 h3 rT hpd
  exact eo_core (g 0) (g 1) (g 2) _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
    (by linarith) (by nlinarith) hmw

theorem tailK2_all0 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC0 x F) (hK : CellK2 x)
    (hN : 0 ≤ (Yf x 3 1 - 1) * (Yf x 4 2 - Yf x 3 2) - Yf x 3 2 * (Yf x 4 1 - Yf x 3 1))
    (hmw : MW x) (hEO : LamF x < 0 → EORows x) :
    IsRupert (Finset.univ.image x) := by
  by_cases h : 0 ≤ LamF x
  · exact tailK2_lampos0 C hC hK h hN
  · exact tailK2_lamneg0 C hC hK (not_le.mp h) hmw hEO

theorem mw_of0 {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hD : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2))
    (hA : 0 < Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2) : MW x := by
  have h3 : Yf x 3 = s • (Yf x 4 - Yf x 0) + t • (Yf x 5 - Yf x 0) + Yf x 0 :=
    eq_add_of_sub_eq H.hx3
  have hid : (-(Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2) + Yf x 3 2 - Yf x 4 2) *
        (Yf x 4 0 - Yf x 3 0 - (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0)) -
      (Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2) *
        ((Yf x 4 0 - 1) * Yf x 3 1 - Yf x 4 1 * (Yf x 3 0 - 1)) =
      t * (Matrix.of ![Yf x 4 - Yf x 0, Yf x 5 - Yf x 0, Yf x 2 - Yf x 0]).det *
        ((Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2)) +
          (Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2)) := by
    rw [h3]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, H.hY0, H.hY2, H.hY6]
    simp; ring
  unfold MW
  rw [hid]
  exact mul_pos (mul_pos H.ht H.a2) (add_pos_of_nonneg_of_pos hD hA)

theorem tailK2_final0 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC0 x F) (hK : CellK2 x) (hEO : LamF x < 0 → EORows x) :
    IsRupert (Finset.univ.image x) := by
  have H : Facts (Yf x) s t := C.facts
  have hD : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
    have := hC.hD; rwa [Dcls_eq H] at this
  have hA : 0 < Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2 := by
    have := hK.hA; rwa [Acell_eq H] at this
  exact tailK2_all0 C hC hK (hN_pos H C.hq1).le (mw_of0 H hD hA) hEO

theorem tailK2_closed0' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC0 x F) (hK : CellK2 x) :
    IsRupert (Finset.univ.image x) :=
  tailK2_final0 C hC hK fun hL => Minimality.TailK2Closed.eoRows_of' C (Minimality.TailK2EO.t_gt_one C hK) hL

/-- The boundary `D = 0` of the class C residue `R` (`p < a`, not cell K2, `Lam >= 0`). -/
def TailResidueRZeroOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      ¬ CellK2 x → 0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → IsRupert (univ.image x)

/-- The corner `D = 0`, `a = p` (so `A = 0`, `r = c`). -/
def TailDclsZeroCornerOpen : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → 0 < ⟪F.N 0, x 3 - x 6⟫ → Dcls x = 0 →
      0 ≤ LamD (Yf x) → Yf x 4 0 = Yf x 3 0 → IsRupert (univ.image x)

theorem tailDclsZero_of (hR0 : TailResidueRZeroOpen) (hC : TailDclsZeroCornerOpen) :
    TailDclsZeroOpen := by
  intro x F s t hdom hT h0 hD
  have C := tailCtx_of hdom hT
  by_cases hL : 0 ≤ LamD (Yf x)
  · rcases lt_trichotomy (Yf x 4 0) (Yf x 3 0) with hap | hap | hap
    · exact isRupert_tailA0' C ⟨h0, hD.le⟩ hap hL
    · exact hC x F s t hdom hT h0 hD hL hap
    · by_cases hK : CellK2 x
      · exact tailK2_closed0' C ⟨h0, hD.ge⟩ hK
      · exact hR0 x F s t hdom hT h0 hD hK hL hap
  · exact Minimality.TailLam2Neg.tail_lam_neg_rupert' F C.hs C.ht C.hx3
      (T24.TailCerts.frameE_det_ne_of_fac F) (not_le.1 hL) C.hnf

end Minimality.TailTies
