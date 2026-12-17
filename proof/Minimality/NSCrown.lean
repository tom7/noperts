module

public import Minimality.B17Bridge
public import Minimality.Split16b
public import Minimality.K3Common
public import Minimality.AxisGen
public import Minimality.EdgeOrbitMirror

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge

namespace Minimality.NSCrown

variable {x : Fin 7 → ℝ³}

/-! ## (1) definitions (depths at `N = x5 - x0`) -/

/-- `NS38`: `z5 <= z2 ∧ z5 <= z3` at `N = x 5 - x 0`. -/
def NS38 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫

/-- `NS46`: `d <= 1 ∧ s <= 1 ∧ z4 <= z6` (`d = Yf x 5 0`). -/
def NS46 (x : Fin 7 → ℝ³) (s : ℝ) : Prop :=
  Yf x 5 0 ≤ 1 ∧ s ≤ 1 ∧ ⟪x 4, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫

/-- the part of Astra's `NSBase` that does not involve the `W` view: `b2 > 0`, `z6 < z2`, `z6 < z3`. -/
def NSBase0 (x : Fin 7 → ℝ³) : Prop :=
  0 < ⟪x 5 - x 0, x 2 - x 0⟫ ∧ ⟪x 6, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫ ∧
    ⟪x 6, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫

theorem ns38_iff_open38 : NS38 x ↔ Open38 x := by
  unfold NS38 Open38
  have e1 : x 5 - x 2 = (x 5 - x 0) - (x 2 - x 0) := by abel
  have e2 : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
  rw [e1, e2]
  simp only [inner_sub_left]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- `NS38` is the same pair of inequalities as `open38_of` produces (Astra: "exactly Open38"). -/
theorem ns38_of_open38 (h : Open38 x) : NS38 x := ns38_iff_open38.2 h

/-! ## (2) rows from the caps -/

theorem b1_nonneg_of {F : S0xFac 9 s0x_S24 x} (hO : OB1 x) (hd : Yf x 5 0 ≤ 1) :
    0 ≤ ⟪x 1 - x 0, x 5 - x 0⟫ := by
  have e : x 1 - x 0 = -(x 0 - x 1) := by abel
  have h5 : x 5 - x 0 = (Yf x 5 0 - 1) • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
    have := hxY F 5
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, this]; module
  have he : 0 < Yf x 5 1 := by
    rw [(TailK1aClose.yf_obl F 5).2.1]; exact (Minimality.T24.M4.type24OfFac F).X2_pos (v := 5) (by decide)
  have hf : 0 < Yf x 5 2 := G11bN3Close.n3c_f5_pos F
  have hg : 0 ≤ ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_nonneg
  rw [e, h5]
  simp only [inner_neg_left, inner_add_right, real_inner_smul_right]
  nlinarith [mul_nonneg (sub_nonneg.2 hd) hg, mul_nonneg he.le (neg_nonneg.2 hO.1),
    mul_nonneg hf.le (neg_nonneg.2 hO.2.1)]

/-- on `CoreRestDomain ∧ RN7 ∧ r > 1`, `d <= 1`: `0 <= b1 < b2`, `b1 <= b6`. -/
theorem cap_rows {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hd : Yf x 5 0 ≤ 1) :
    0 ≤ ⟪x 1 - x 0, x 5 - x 0⟫ ∧ ⟪x 1 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫ ∧
      ⟪x 1 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫ := by
  have hr' : 1 < oblX6 x 3 := by rw [← A8.yf32_eq F]; exact hr
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hw : 0 < omega3 x := w_pos hCR
  have h2B := Split16b.capB_pos F hCR.1 hRN hs ht hM
  have h2C := Split16b.capC_nonneg hCR hr'
  have hb1 := b1_nonneg_of (F := F) hCR.1 hd
  simp only [inner_add_left, real_inner_smul_left] at h2B h2C
  have q1 : ⟪x 1 - x 0, x 5 - x 0⟫ = -⟪x 0 - x 1, x 5 - x 0⟫ := by
    rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left]
  have q2 : ⟪x 2 - x 0, x 5 - x 0⟫ = ⟪x 2 - x 1, x 5 - x 0⟫ - ⟪x 0 - x 1, x 5 - x 0⟫ := by
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_left]
  have q6 : ⟪x 6 - x 0, x 5 - x 0⟫ = ⟪x 6 - x 1, x 5 - x 0⟫ - ⟪x 0 - x 1, x 5 - x 0⟫ := by
    rw [show x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) by abel, inner_sub_left]
  rw [q1] at hb1
  have p2 : 0 < ⟪x 2 - x 1, x 5 - x 0⟫ := by
    by_contra h; push Not at h; nlinarith [mul_nonneg hw.le (neg_nonneg.2 h)]
  have p6 : 0 ≤ ⟪x 6 - x 1, x 5 - x 0⟫ := by
    by_contra h; push Not at h; nlinarith [mul_nonneg hw.le (neg_nonneg.2 h.le), mul_pos hw (neg_pos.2 h)]
  refine ⟨by rw [q1]; linarith, ?_, ?_⟩
  · rw [q1, q2]; linarith
  · rw [q1, q6]; linarith

/-- `z6 < z3` on the domain (`(8)`), in `b`-form. -/
theorem b63 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) :
    ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫ := by
  have hr' : 1 < oblX6 x 3 := by rw [← A8.yf32_eq F]; exact hr
  have h := Split16b.z3_gt_z6_of_dom F hCR hRN hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 hr'
  simp only [inner_sub_left]; linarith

/-! ## (3) crown_reduce, `d <= 1` -/

/-- `sector125_closer` with the facet-8 row as a hypothesis (so that `s = 1`, `n8.E < 0` is allowed). -/
theorem sector125_closer' (F : S0xFac 9 s0x_S24 x)
    (h5 : 0 ≤ ⟪F.N 5, x 5 - x 0⟫) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (h8 : LexPos3 (-⟪F.N 8, x 5 - x 0⟫) (-⟪F.N 8, x 2 - x 0⟫) (-⟪F.N 8, x 4 - x 0⟫))
    (prs : List (ℕ × ℕ)) (h : ∀ p ∈ prs, LL x (x 5 - x 0) (x 2 - x 0) (x 4 - x 0)
      (rimW (p.1 : ℕ)) (rimW (p.2 : ℕ))) (hok : pairsRU 5 prs = true) : Gen.LexAny F := by
  refine gen_closer F rimW (by norm_num) rimW_inj _ _ rimW_cyc (x 5 - x 0) (x 2 - x 0) (x 4 - x 0) ?_ ?_
    prs h hok
  · intro t' ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl
    · exact fac_NEM_5 F h5
    · exact lp_pos (f5_n6 F)
    · exact lp_pos h7
  · intro t' ht'
    by_cases h8' : t' = 8
    · subst h8'; exact h8
    · exact fac_NEM_dn F t' (by revert ht' h8'; revert t'; decide)

/-- `d1_gt_open38` with the facet-8 row as a hypothesis. -/
theorem d1_gt_open38' (F : S0xFac 9 s0x_S24 x)
    (h5 : 0 ≤ ⟪F.N 5, x 5 - x 0⟫) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (h8 : LexPos3 (-⟪F.N 8, x 5 - x 0⟫) (-⟪F.N 8, x 2 - x 0⟫) (-⟪F.N 8, x 4 - x 0⟫))
    (hb12 : ⟪x 1 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫)
    (hb63 : ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫) (hnl : ¬ Gen.LexAny F) : Open38 x := by
  have c0 : rimW ((0 : ℕ) : ZMod 5) = 1 := by decide
  have c1 : rimW ((1 : ℕ) : ZMod 5) = 2 := by decide
  have c2 : rimW ((2 : ℕ) : ZMod 5) = 5 := by decide
  have c3 : rimW ((3 : ℕ) : ZMod 5) = 3 := by decide
  have c4 : rimW ((4 : ℕ) : ZMod 5) = 6 := by decide
  by_contra hO
  have hd : ⟪x 2 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ ∨
      ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    by_contra hh; push Not at hh
    exact hO (open38_of hh.1 hh.2)
  apply hnl
  rcases hd with hd | hd
  · refine sector125_closer' F h5 h7 h8 [(0, 1), (1, 2), (4, 3)] ?_ (by decide)
    intro pr hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl
    · simp only [c0, c1]; exact llb x hb12
    · simp only [c1, c2]; exact llb x hd
    · simp only [c4, c3]; exact llb x hb63
  · refine sector125_closer' F h5 h7 h8 [(0, 1), (3, 2), (4, 3)] ?_ (by decide)
    intro pr hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl
    · simp only [c0, c1]; exact llb x hb12
    · simp only [c3, c2]; exact llb x hd
    · simp only [c4, c3]; exact llb x hb63

/-- facet-8 row of `d1_gt_open38'` from `s > 1`, or from `s = 1 ∧ n8.E < 0`. -/
theorem h8_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t)
    (h : 1 < s ∨ (s = 1 ∧ ⟪F.N 8, x 2 - x 0⟫ < 0)) :
    LexPos3 (-⟪F.N 8, x 5 - x 0⟫) (-⟪F.N 8, x 2 - x 0⟫) (-⟪F.N 8, x 4 - x 0⟫) := by
  obtain ⟨h1, -, h3⟩ := n8_F5_sign F hx3 ht
  rcases h with h | ⟨h, hE⟩
  · exact lp_neg (h1 h)
  · exact lp_tie (by rw [h3 h, neg_zero]) (neg_pos.2 hE)

/-- **crown_reduce, `d <= 1`** (needs `h7 : n7.N > 0`, the `b2`/`W` input of Astra sec. 1).
`s > 1 → NS38`; `s <= 1 → NS38 ∨ NS46`. -/
theorem crown_reduce_le {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hd : Yf x 5 0 ≤ 1)
    (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫) :
    (1 < s → NS38 x) ∧ (s ≤ 1 → NS38 x ∨ NS46 x s) := by
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hnl : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  obtain ⟨hb1, hb12, hb16⟩ := cap_rows hCR hRN hr hd
  have hb63 := b63 hCR hRN hr
  have h5 := h5_of_d (F := F) hd
  have hst : 1 < s + t := hst_of_fac F hM hs ht
  refine ⟨fun h => ns38_of_open38 (d1_gt_open38 F hM ht h h5 h7 hb12 hb63 hnl), fun h => ?_⟩
  by_cases hE : s = 1 ∧ ⟪F.N 8, x 2 - x 0⟫ < 0
  · exact Or.inl (ns38_of_open38 (d1_gt_open38' F h5 h7 (h8_of F hM ht (Or.inr hE)) hb12 hb63 hnl))
  · by_cases h46 : ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 4 - x 0, x 5 - x 0⟫
    · refine Or.inl (ns38_of_open38 (d1_le_open38 F hM hs ht hst h ?_ h5 h7 hb1 hb12 hb16 h46 hnl))
      intro h1
      by_contra hc
      exact hE ⟨h1, not_le.1 hc⟩
    · refine Or.inr ⟨hd, h, ?_⟩
      push Not at h46
      simp only [inner_sub_left] at h46; linarith

/-! ## `d > 1`: reduction conditional on `b2 > 0` and `n7.N > 0` (Astra sec. 1b, not formalized) -/

theorem crown_reduce_gt {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : G13Corner3Proof.RN7 x F) (hr : 1 < Yf x 3 2) (hd : 1 < Yf x 5 0)
    (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫) (hb2 : 0 < ⟪x 2 - x 0, x 5 - x 0⟫) (hs1 : 1 < s) : NS38 x := by
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hnl : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have h5 : ⟪F.N 5, x 5 - x 0⟫ < 0 := (n5_F5_neg_iff F).2 hd
  have hb63 := b63 hCR hRN hr
  exact ns38_of_open38 (open38_of_gt F hM hs1 ht h5 h7 hb2
    (ne_of_gt hb63) hnl)

theorem crown_reduce_gt_lt {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hd : 1 < Yf x 5 0)
    (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫) (hb2 : 0 < ⟪x 2 - x 0, x 5 - x 0⟫) (hs1 : s < 1)
    (hne : ⟪x 4 - x 0, x 5 - x 0⟫ ≠ ⟪x 6 - x 0, x 5 - x 0⟫) : NS38 x := by
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hnl : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have h5 : ⟪F.N 5, x 5 - x 0⟫ < 0 := (n5_F5_neg_iff F).2 hd
  exact ns38_of_open38 (open38_of_lt F hM hs hs1 ht (hst_of_fac F hM hs ht) h5 h7
    hb2 hne hnl)

end Minimality.NSCrown
