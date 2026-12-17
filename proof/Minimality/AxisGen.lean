module

public import Minimality.Axis24

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.ChainAssembly Minimality.T24.Corner Minimality.B17 Minimality.CoverOB1 Minimality.T24.Sym Minimality.Wire60
open Minimality.Axis24

namespace Minimality.AxisGen

variable {x : Fin 7 → ℝ³}

section closers
variable (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
theorem gx_c1 (f0 : FU F b d e 0) (f3 : FU F b d e 3) (f5 : FU F b d e 5) (f8 : FU F b d e 8)
    (f1 : FD F b d e 1) (f4 : FD F b d e 4)
    (h01 : LL x b d e 0 1) (h16 : LL x b d e 1 6) : Gen.LexAny F := by
  refine gen_closer F Minimality.Axis24.axC1 (by norm_num) Minimality.Axis24.axC1_inj _ _ Minimality.Axis24.axC1_cyc b d e ?_ ?_ [(0, 1), (1, 2)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact h01
    · exact h16

theorem gx_c2 (f0 : FU F b d e 0) (f3 : FU F b d e 3) (f5 : FU F b d e 5) (f7 : FU F b d e 7)
    (f1 : FD F b d e 1) (f4 : FD F b d e 4) (f8 : FD F b d e 8)
    (h01 : LL x b d e 0 1) (h16 : LL x b d e 1 6) (h63 : LL x b d e 6 3) : Gen.LexAny F := by
  refine gen_closer F Minimality.Axis24.axC2 (by norm_num) Minimality.Axis24.axC2_inj _ _ Minimality.Axis24.axC2_cyc b d e ?_ ?_ [(0, 1), (1, 2), (2, 3)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h01
    · exact h16
    · exact h63

theorem gx_c3 (f0 : FU F b d e 0) (f2 : FU F b d e 2) (f5 : FU F b d e 5) (f6 : FU F b d e 6)
    (f8 : FU F b d e 8) (f1 : FD F b d e 1) (f3 : FD F b d e 3) (f4 : FD F b d e 4)
    (h01 : LL x b d e 0 1) (h16 : LL x b d e 1 6) (h64 : LL x b d e 6 4)
    (h : LL x b d e 4 3 ∨ LL x b d e 5 3) : Gen.LexAny F := by
  rcases h with h | h
  · refine gen_closer F Minimality.Axis24.axC3 (by norm_num) Minimality.Axis24.axC3_inj _ _ Minimality.Axis24.axC3_cyc b d e ?_ ?_
      [(0, 1), (1, 2), (2, 3), (3, 4)] ?_ (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact h01
      · exact h16
      · exact h64
      · exact h
  · refine gen_closer F Minimality.Axis24.axC3 (by norm_num) Minimality.Axis24.axC3_inj _ _ Minimality.Axis24.axC3_cyc b d e ?_ ?_
      [(0, 1), (1, 2), (2, 3), (5, 4)] ?_ (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact h01
      · exact h16
      · exact h64
      · exact h

theorem gx_c4 (f0 : FU F b d e 0) (f2 : FU F b d e 2) (f5 : FU F b d e 5) (f6 : FU F b d e 6)
    (f7 : FU F b d e 7) (f1 : FD F b d e 1) (f3 : FD F b d e 3) (f8 : FD F b d e 8)
    (h01 : LL x b d e 0 1) (h16 : LL x b d e 1 6) (h63 : LL x b d e 6 3) : Gen.LexAny F := by
  refine gen_closer F Minimality.Axis24.axC4 (by norm_num) Minimality.Axis24.axC4_inj _ _ Minimality.Axis24.axC4_cyc b d e ?_ ?_ [(0, 1), (1, 2), (2, 3)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact h01
    · exact h16
    · exact h63

end closers

/-! ## the generalized axis view `b = B - h0 A` -/

section gen
variable (F : S0xFac 9 s0x_S24 x) (h0 : ℝ)

/-- the first view direction `B - h0 A` -/
noncomputable def axVb (x : Fin 7 → ℝ³) (h0 : ℝ) : ℝ³ := (x 2 - x 1) - h0 • (x 0 - x 1)

theorem ipA : ⟪x 0 - x 1, axVb x h0⟫ = Gm x 0 1 - h0 * Gm x 0 0 := by
  have a : ⟪x 0 - x 1, x 2 - x 1⟫ = Gm x 0 1 := rfl
  have b : ⟪x 0 - x 1, x 0 - x 1⟫ = Gm x 0 0 := rfl
  unfold axVb; rw [inner_sub_right, real_inner_smul_right, a, b]

theorem ipB : ⟪x 2 - x 1, axVb x h0⟫ = Gm x 1 1 - h0 * Gm x 0 1 := by
  have a : ⟪x 2 - x 1, x 2 - x 1⟫ = Gm x 1 1 := rfl
  have b : ⟪x 2 - x 1, x 0 - x 1⟫ = Gm x 0 1 := by rw [real_inner_comm]; rfl
  unfold axVb; rw [inner_sub_right, real_inner_smul_right, a, b]

theorem ipC : ⟪x 6 - x 1, axVb x h0⟫ = Gm x 1 2 - h0 * Gm x 0 2 := by
  have a : ⟪x 6 - x 1, x 2 - x 1⟫ = Gm x 1 2 := by rw [real_inner_comm]; rfl
  have b : ⟪x 6 - x 1, x 0 - x 1⟫ = Gm x 0 2 := by rw [real_inner_comm]; rfl
  unfold axVb; rw [inner_sub_right, real_inner_smul_right, a, b]

theorem ip_l (F : S0xFac 9 s0x_S24 x) (h0 : ℝ) (l : Fin 7) :
    ⟪x l - x 1, axVb x h0⟫ = oblX0 x l * (Gm x 0 1 - h0 * Gm x 0 0) + oblX2 x l * (Gm x 1 1 - h0 * Gm x 0 1)
      + oblX6 x l * (Gm x 1 2 - h0 * Gm x 0 2) := by
  rw [Cell2LC.hrep x F l]
  simp only [inner_add_left, real_inner_smul_left]
  rw [ipA, ipB, ipC]

theorem Nb (t : Fin 9) :
    ⟪F.N t, axVb x h0⟫ = (F.f t (x 2) - F.f t (x 1)) - h0 * (F.f t (x 0) - F.f t (x 1)) := by
  unfold axVb
  rw [inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

/-- facet lex signs at the view `(B - h0 A, -A, -C)`, `0 ≤ h0 < 1` -/
theorem gf0 : FU F (axVb x h0) (x 1 - x 0) (x 1 - x 6) 0 := by
  have e1 : ⟪F.N 0, axVb x h0⟫ = 0 := by
    rw [Nb, F.zero 0 2 (by decide), F.zero 0 1 (by decide), F.zero 0 0 (by decide)]; ring
  have e2 : ⟪F.N 0, x 1 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; simp
  have e3 : 0 < ⟪F.N 0, x 1 - x 6⟫ := by
    rw [F.inner_sub, F.zero 0 1 (by decide)]; linarith [F.neg 0 6 (by decide)]
  exact lp_tie2 e1 e2 e3

theorem gf1 : FD F (axVb x h0) (x 1 - x 0) (x 1 - x 6) 1 := by
  have ha : ⟪F.N 1, axVb x h0⟫ < 0 := by
    rw [Nb, F.zero 1 1 (by decide), F.zero 1 0 (by decide)]
    linarith [F.neg 1 2 (by decide)]
  exact fd_of ha.le (fun h => absurd h ha.ne)

theorem gf5 (h0n : 0 ≤ h0) : FU F (axVb x h0) (x 1 - x 0) (x 1 - x 6) 5 := by
  have n0 := F.neg 5 0 (by decide)
  have ha : 0 ≤ ⟪F.N 5, axVb x h0⟫ := by
    rw [Nb, F.zero 5 1 (by decide), F.zero 5 2 (by decide)]
    nlinarith [mul_nonneg h0n (neg_nonneg.2 n0.le)]
  have e2 : 0 < ⟪F.N 5, x 1 - x 0⟫ := by
    rw [F.inner_sub, F.zero 5 1 (by decide)]; linarith
  exact fu_of ha (fun _ => e2)

theorem gf2 (h1 : h0 < 1) : FU F (axVb x h0) (x 1 - x 0) (x 1 - x 6) 2 := by
  have n1 := F.neg 2 1 (by decide)
  have ha : 0 < ⟪F.N 2, axVb x h0⟫ := by
    rw [Nb, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]
    nlinarith [mul_pos (neg_pos.2 n1) (sub_pos.2 h1)]
  exact fu_of ha.le (fun h => absurd h ha.ne')

theorem gf67 (t : Fin 9) (h2 : (2 : Fin 7) ∈ s0x_S24 t) (h1' : (1 : Fin 7) ∉ s0x_S24 t)
    (h0' : (0 : Fin 7) ∉ s0x_S24 t) (h0n : 0 ≤ h0) (h1 : h0 < 1) :
    FU F (axVb x h0) (x 1 - x 0) (x 1 - x 6) t := by
  have n1 := F.neg t 1 h1'
  have n0 := F.neg t 0 h0'
  have ha : 0 < ⟪F.N t, axVb x h0⟫ := by
    rw [Nb, F.zero t 2 h2]
    nlinarith [mul_pos (neg_pos.2 n1) (sub_pos.2 h1), mul_nonneg h0n (neg_nonneg.2 n0.le)]
  exact fu_of ha.le (fun h => absurd h ha.ne')

theorem gf4 (h0n : 0 ≤ h0) (hn : ⟪F.N 4, x 2 - x 1⟫ ≤ 0) :
    FD F (axVb x h0) (x 1 - x 0) (x 1 - x 6) 4 := by
  have n1 := F.neg 4 1 (by decide)
  have hb : ⟪F.N 4, axVb x h0⟫ ≤ 0 := by
    rw [F.inner_sub] at hn
    rw [Nb, F.zero 4 0 (by decide)]
    nlinarith [mul_nonneg h0n (neg_nonneg.2 n1.le)]
  refine fd_of hb (fun _ => ?_)
  rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith

theorem gf3 :
    FU F (axVb x h0) (x 1 - x 0) (x 1 - x 6) 3 ∨ FD F (axVb x h0) (x 1 - x 0) (x 1 - x 6) 3 := by
  by_cases h : 0 < ⟪F.N 3, axVb x h0⟫
  · exact Or.inl (fu_of h.le (fun h0 => absurd h0 h.ne'))
  · refine Or.inr (fd_of (not_lt.1 h) (fun _ => ?_))
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]

theorem gf8 :
    FU F (axVb x h0) (x 1 - x 0) (x 1 - x 6) 8 ∨ FD F (axVb x h0) (x 1 - x 0) (x 1 - x 6) 8 := by
  have hc : ⟪F.N 8, x 1 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 8 6 (by decide)]; linarith [F.neg 8 1 (by decide)]
  exact dich hc

end gen

/-! ## vertex order -/

theorem gl01 {h0 : ℝ} (hg : 0 < Gm x 0 0) (hz : Gm x 0 1 - h0 * Gm x 0 0 ≤ 0) :
    LL x (axVb x h0) (x 1 - x 0) (x 1 - x 6) 0 1 := by
  have g00 : ⟪x 0 - x 1, x 0 - x 1⟫ = Gm x 0 0 := rfl
  have hA : x 1 - x 0 = -(x 0 - x 1) := by abel
  have e1 : ⟪x 0, axVb x h0⟫ ≤ ⟪x 1, axVb x h0⟫ := by
    have := ipA (x := x) h0
    rw [← sub_in, ] at *
    have h2 : ⟪x 0 - x 1, axVb x h0⟫ = ⟪x 0, axVb x h0⟫ - ⟪x 1, axVb x h0⟫ := (sub_in 0 1 _).symm
    linarith
  have e2 : ⟪x 0, x 1 - x 0⟫ < ⟪x 1, x 1 - x 0⟫ := by
    have : ⟪x 1, x 1 - x 0⟫ - ⟪x 0, x 1 - x 0⟫ = Gm x 0 0 := by
      rw [sub_in, hA, inner_neg_left, inner_neg_right, neg_neg, g00]
    linarith
  exact ll_of_le_tie e1 e2

theorem gl16 {h0 : ℝ} (hz : Gm x 1 2 - h0 * Gm x 0 2 = 0) (hj : Gm x 0 2 < 0) :
    LL x (axVb x h0) (x 1 - x 0) (x 1 - x 6) 1 6 := by
  have g02 : ⟪x 0 - x 1, x 6 - x 1⟫ = Gm x 0 2 := rfl
  have hA : x 1 - x 0 = -(x 0 - x 1) := by abel
  have e1 : ⟪x 1, axVb x h0⟫ = ⟪x 6, axVb x h0⟫ := by
    have := ipC (x := x) h0
    have h2 : ⟪x 6 - x 1, axVb x h0⟫ = ⟪x 6, axVb x h0⟫ - ⟪x 1, axVb x h0⟫ := (sub_in 6 1 _).symm
    linarith
  have e2 : ⟪x 1, x 1 - x 0⟫ < ⟪x 6, x 1 - x 0⟫ := by
    have : ⟪x 6, x 1 - x 0⟫ - ⟪x 1, x 1 - x 0⟫ = -Gm x 0 2 := by
      rw [sub_in, hA, inner_neg_right, real_inner_comm, g02]
    linarith
  exact ll_of_eq_lt e1 e2

theorem gl6l {h0 : ℝ} (l : Fin 7) (hz : Gm x 1 2 - h0 * Gm x 0 2 = 0)
    (hl : 0 < ⟪x l - x 1, axVb x h0⟫) : LL x (axVb x h0) (x 1 - x 0) (x 1 - x 6) 6 l := by
  have h2 : ⟪x l - x 6, axVb x h0⟫ = ⟪x l - x 1, axVb x h0⟫ - ⟪x 6 - x 1, axVb x h0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have := ipC (x := x) h0
  apply ll_of_lt
  have h3 : ⟪x l, axVb x h0⟫ - ⟪x 6, axVb x h0⟫ = ⟪x l - x 6, axVb x h0⟫ := sub_in l 6 _
  linarith

/-- depth of vertex `l` at the first view, cleared of the denominator `j`. -/
theorem zl_key (F : S0xFac 9 s0x_S24 x) {i j k : ℝ} (hj0 : 0 < j)
    (hi : Gm x 0 1 = -i) (hj : Gm x 0 2 = -j) (hk : Gm x 1 2 = -k) (l : Fin 7) :
    j * ⟪x l - x 1, axVb x (k / j)⟫ =
      oblX2 x l * (Gm x 1 1 * j + i * k) - oblX0 x l * (i * j + Gm x 0 0 * k) := by
  rw [ip_l F, hi, hj, hk]
  field_simp
  ring

/-! ## the axis lemma, general form -/

/-- **Axis lex view (general form).** `i = -G01 ≥ 0`, `j = -G02 > k = -G12 ≥ 0`, and the three
strict inequalities (1) at `x3, x4, x5`; the quad relation and `a + c ≥ 1`.  View `(B - (k/j) A, -A, -C)`. -/
theorem axis_lexAny (F : S0xFac 9 s0x_S24 x) {s t i j k : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t)
    (hac : 1 ≤ oblX0 x 4 + oblX6 x 4)
    (hi0 : 0 ≤ i) (hk0 : 0 ≤ k) (hjk : k < j)
    (hi : Gm x 0 1 = -i) (hj : Gm x 0 2 = -j) (hk : Gm x 1 2 = -k)
    (h3 : (i * j + Gm x 0 0 * k) * oblX0 x 3 < (Gm x 1 1 * j + i * k) * oblX2 x 3)
    (h4 : (i * j + Gm x 0 0 * k) * oblX0 x 4 < (Gm x 1 1 * j + i * k) * oblX2 x 4)
    (h5 : (i * j + Gm x 0 0 * k) * oblX0 x 5 < (Gm x 1 1 * j + i * k) * oblX2 x 5) :
    Gen.LexAny F := by
  have hj0 : 0 < j := by linarith
  have hst := hst_of_fac F hx3 hs ht
  have hg := gm_pos F 0
  set h0 := k / j with hh0
  have h0n : 0 ≤ h0 := div_nonneg hk0 hj0.le
  have h01 : h0 < 1 := (div_lt_one hj0).2 hjk
  have hzC : Gm x 1 2 - h0 * Gm x 0 2 = 0 := by rw [hk, hj, hh0]; field_simp; ring
  have hzA : Gm x 0 1 - h0 * Gm x 0 0 ≤ 0 := by
    rw [hi]; nlinarith [mul_nonneg h0n hg.le]
  have pos : ∀ l : Fin 7, (i * j + Gm x 0 0 * k) * oblX0 x l < (Gm x 1 1 * j + i * k) * oblX2 x l →
      0 < ⟪x l - x 1, axVb x h0⟫ := by
    intro l hl
    have := zl_key F hj0 hi hj hk l
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hj0.le (neg_nonneg.2 hc)]
  have l01 := gl01 hg hzA
  have l16 := gl16 hzC (by rw [hj]; linarith)
  have l63 := gl6l 3 hzC (pos 3 h3)
  have l64 := gl6l 4 hzC (pos 4 h4)
  have l65 := gl6l 5 hzC (pos 5 h5)
  have l04 := ll_trans (ll_trans l01 l16) l64
  have l05 := ll_trans (ll_trans l01 l16) l65
  have hv := valley hx3 hs ht hst _ _ _ l04 l05
  have f0 := gf0 F h0
  have f1 := gf1 F h0
  have f2 := gf2 F h0 h01
  have f5 := gf5 F h0 h0n
  have f6 := gf67 F h0 6 (by decide) (by decide) (by decide) h0n h01
  have f7 := gf67 F h0 7 (by decide) (by decide) (by decide) h0n h01
  have f4 := gf4 F h0 h0n (axn4 F hac)
  rcases gf3 F h0 with f3 | f3 <;> rcases gf8 F h0 with f8 | f8
  · exact gx_c1 F _ _ _ f0 f3 f5 f8 f1 f4 l01 l16
  · exact gx_c2 F _ _ _ f0 f3 f5 f7 f1 f4 f8 l01 l16 l63
  · exact gx_c3 F _ _ _ f0 f2 f5 f6 f8 f1 f3 f4 l01 l16 l64 hv
  · exact gx_c4 F _ _ _ f0 f2 f5 f6 f7 f1 f3 f8 l01 l16 l63

/-- the `i = k = 0` case recovers `axis_lexAny0` (same hypotheses). -/
theorem axis_lexAny0' (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t)
    (hac : 1 ≤ oblX0 x 4 + oblX6 x 4)
    (h01 : Gm x 0 1 = 0) (h12 : Gm x 1 2 = 0) (hj : Gm x 0 2 < 0) : Gen.LexAny F := by
  have T := Minimality.T24.M4.type24OfFac F
  have hX := gm_pos F 1
  have q : ∀ l : Fin 7, ¬ l ∈ ({0, 1, 6} : Finset (Fin 7)) →
      (0 * (-Gm x 0 2) + Gm x 0 0 * 0) * oblX0 x l < (Gm x 1 1 * (-Gm x 0 2) + 0 * 0) * oblX2 x l := by
    intro l hl
    have := T.X2_pos (v := l) hl
    nlinarith [mul_pos hX (neg_pos.2 hj)]
  exact axis_lexAny F hx3 hs ht hac (le_refl 0) (le_refl 0) (neg_pos.2 hj) (by rw [h01]; ring)
    (by ring) (by rw [h12]; ring) (q 3 (by decide)) (q 4 (by decide)) (q 5 (by decide))

theorem gmx_pi24_00 (x : Fin 7 → ℝ³) : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := by simp [Gm, frameGram, pi24]
theorem gmx_pi24_11 (x : Fin 7 → ℝ³) : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := by simp [Gm, frameGram, pi24]

/-- **Axis lex view (general form), mirror.** `j ≥ 0`, `i = -G01 > k = -G12 ≥ 0`, `d + e ≥ 1`,
and the mirrored inequalities (1) (with `Y = G22`, coefficients on `C`). -/
theorem axis_lexAny_mirror (F : S0xFac 9 s0x_S24 x) {s t i j k : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t)
    (hac : 1 ≤ oblX0 x 5 + oblX2 x 5)
    (hj0 : 0 ≤ j) (hk0 : 0 ≤ k) (hik : k < i)
    (hi : Gm x 0 1 = -i) (hj : Gm x 0 2 = -j) (hk : Gm x 1 2 = -k)
    (h3 : (j * i + Gm x 0 0 * k) * oblX0 x 3 < (Gm x 2 2 * i + j * k) * oblX6 x 3)
    (h4 : (j * i + Gm x 0 0 * k) * oblX0 x 5 < (Gm x 2 2 * i + j * k) * oblX6 x 5)
    (h5 : (j * i + Gm x 0 0 * k) * oblX0 x 4 < (Gm x 2 2 * i + j * k) * oblX6 x 4) :
    Gen.LexAny F := by
  apply lexAny_sym F
  obtain ⟨u30, u31, u32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  obtain ⟨u40, u41, u42⟩ := G13Q.yf_pi24_swapQ F 4 5 rfl
  obtain ⟨u50, u51, u52⟩ := G13Q.yf_pi24_swapQ F 5 4 rfl
  obtain ⟨o30, o31, o32⟩ := yf_obl (sym24 F) 3
  obtain ⟨o40, o41, o42⟩ := yf_obl (sym24 F) 4
  obtain ⟨o50, o51, o52⟩ := yf_obl (sym24 F) 5
  obtain ⟨p30, p31, p32⟩ := yf_obl F 3
  obtain ⟨p40, p41, p42⟩ := yf_obl F 4
  obtain ⟨p50, p51, p52⟩ := yf_obl F 5
  refine axis_lexAny (sym24 F) (s := t) (t := s) (i := j) (j := i) (k := k) ?_ ht hs ?_ hj0 hk0 hik
    ?_ ?_ ?_ ?_ ?_ ?_
  · change x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
    rw [add_comm]; exact hx3
  · rw [← o40, ← o42, u40, u42, p50, p51]; exact hac
  · rw [gm_pi24_01]; exact hj
  · rw [gm_pi24_02]; exact hi
  · rw [gm_pi24_12]; exact hk
  · rw [gmx_pi24_00, gmx_pi24_11, ← o30, ← o31, u30, u31, p30, p32]; exact h3
  · rw [gmx_pi24_00, gmx_pi24_11, ← o40, ← o41, u40, u41, p50, p52]; exact h4
  · rw [gmx_pi24_00, gmx_pi24_11, ← o50, ← o51, u50, u51, p40, p42]; exact h5

end Minimality.AxisGen
