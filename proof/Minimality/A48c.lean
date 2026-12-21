module

public import Minimality.A52

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.LexCell Minimality.Split
open Minimality.T24.SAT Minimality.A41f
open Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.O38SubC
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.A41f2
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b Minimality.A41j
open Minimality.A42ge Minimality.A48


/-! # A48c: Astra A48 sec. 2 (the `n8(Z) = 0` endpoint) and sec. 3 (`Orth235`) -/

namespace Minimality.A48c

variable {x : Fin 7 → ℝ³}

/-! ## pure: orthogonal frames -/

theorem odet {a b c : ℝ³} (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0)
    (ha : 0 < ⟪a, a⟫) (hb : 0 < ⟪b, b⟫) (hc : 0 < ⟪c, c⟫) : Minimality.det3 a b c ≠ 0 := by
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact hab
  have hca : ⟪c, a⟫ = 0 := by rw [real_inner_comm]; exact hac
  have hcb : ⟪c, b⟫ = 0 := by rw [real_inner_comm]; exact hbc
  have hsq : Minimality.det3 a b c * Minimality.det3 a b c = ⟪a, a⟫ * ⟪b, b⟫ * ⟪c, c⟫ := by
    rw [Gen.det3_mul_det3_ortho, hab, hac, hbc, hba, hca, hcb]; ring
  intro h0
  rw [h0] at hsq
  have := mul_pos (mul_pos ha hb) hc
  linarith

/-- the inner product in an orthogonal frame. -/
theorem odec {a b c : ℝ³} (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0)
    (ha : 0 < ⟪a, a⟫) (hb : 0 < ⟪b, b⟫) (hc : 0 < ⟪c, c⟫) (m q : ℝ³) :
    ⟪m, q⟫ = ⟪m, a⟫ * (⟪q, a⟫ / ⟪a, a⟫) + ⟪m, b⟫ * (⟪q, b⟫ / ⟪b, b⟫) +
      ⟪m, c⟫ * (⟪q, c⟫ / ⟪c, c⟫) := by
  have hdet := odet hab hac hbc ha hb hc
  have hba : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact hab
  have hca : ⟪c, a⟫ = 0 := by rw [real_inner_comm]; exact hac
  have hcb : ⟪c, b⟫ = 0 := by rw [real_inner_comm]; exact hbc
  have hW := perp_basis_zero hdet
    (W := q - ((⟪q, a⟫ / ⟪a, a⟫) • a + (⟪q, b⟫ / ⟪b, b⟫) • b + (⟪q, c⟫ / ⟪c, c⟫) • c)) ?_ ?_ ?_
  · have hm := sub_eq_zero.1 hW
    conv_lhs => rw [hm]
    simp only [inner_add_right, real_inner_smul_right]
    ring
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hba, hca]
    rw [div_mul_cancel₀ _ ha.ne']; ring
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hab, hcb]
    rw [div_mul_cancel₀ _ hb.ne']; ring
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hac, hbc]
    rw [div_mul_cancel₀ _ hc.ne']; ring

/-! ## sec. 2: the rim `5 2 6 3` closer with facets 3 and 8 tangent at `Z` -/

/-- generalization of `A52.n8_closer`: lex view `(Z, d1, d2)`, facets 3 and 8 resolved down by the lex
tail, rim `5 2 6 3` unimodal. -/
theorem closer5263 (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) {Z d1 d2 : ℝ³}
    (hS : SweepSigns F Z)
    (h3 : LexPos3 (-⟪F.N 3, Z⟫) (-⟪F.N 3, d1⟫) (-⟪F.N 3, d2⟫))
    (h8 : LexPos3 (-⟪F.N 8, Z⟫) (-⟪F.N 8, d1⟫) (-⟪F.N 8, d2⟫))
    (hy : LexPos3 ⟪x 2 - x 5, Z⟫ ⟪x 2 - x 5, d1⟫ ⟪x 2 - x 5, d2⟫)
    (hJ : LexPos3 ⟪x 6 - x 2, Z⟫ ⟪x 6 - x 2, d1⟫ ⟪x 6 - x 2, d2⟫)
    (h63 : 0 < ⟪x 3 - x 6, Z⟫) (h53 : 0 < ⟪x 3 - x 5, Z⟫) : False := by
  obtain ⟨s0, s1, s2, s4, s5, s3, s6, s7⟩ := hS
  apply hL
  refine gen_closer F A52.c5263 (by norm_num) A52.c5263_inj _ _ A52.c5263_cyc Z d1 d2 ?_ ?_
    [(0, 1), (1, 2), (2, 3), (0, 3)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Or.inl s6
    · exact Or.inl s7
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact h3
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact h8
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact A52.llG (v := 5) (w := 2) hy
    · exact A52.llG (v := 2) (w := 6) hJ
    · exact A52.llG (v := 6) (w := 3) (Or.inl h63)
    · exact A52.llG (v := 5) (w := 3) (Or.inl h53)

set_option maxHeartbeats 1000000 in
/-- sec. 2 core (also used in sec. 3c): at a direction `Z` in the planes of facets 3 and 8 with
`y.Z = T.Z = 0`, `D.Z <= 0`, the lex view `(Z, J_N Q3 - J_3 Np, J)` (`J = x6 - x2`, `Np` the
projection of `N` to `Z^perp`) closes the rim `5 2 6 3`, provided `D.T > 0` or `n3(T) >= 0`. -/
theorem n8core (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) {Z : ℝ³} (hSZ : SweepSigns F Z)
    (h53 : 0 < ⟪x 3 - x 5, Z⟫) (hNZ : 0 < ⟪x 5 - x 0, Z⟫) (h3Z : ⟪F.N 3, Z⟫ = 0)
    (hyZ : ⟪x 2 - x 5, Z⟫ = 0) (hTZ : ⟪x 2 - x 6, Z⟫ = 0) (hDZ : ⟪x 4 - x 6, Z⟫ ≤ 0)
    (h8Z : ⟪F.N 8, Z⟫ = 0) (h8N : ⟪F.N 8, x 5 - x 0⟫ < 0) (hyN : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫)
    (hGN : ⟪x 6 - x 5, x 5 - x 0⟫ < 0)
    (hDT : 0 < ⟪x 4 - x 6, x 2 - x 6⟫ ∨ (0 ≤ ⟪F.N 3, x 2 - x 6⟫ ∧ 0 < ⟪x 4 - x 6, x 5 - x 0⟫)) :
    False := by
  set N := x 5 - x 0 with hNdef
  set Q := F.N 3 with hQ
  set Q8 := F.N 8 with hQ8
  have hzz : 0 < ⟪Z, Z⟫ := real_inner_self_pos.2 (by intro h0; rw [h0] at hNZ; simp at hNZ)
  have hQN : ⟪Q, N⟫ = 0 := A52.fz F 3 5 0 (by decide) (by decide)
  have hQy : ⟪Q, x 2 - x 5⟫ < 0 := A52.fn F 3 2 5 (by decide) (by decide)
  have hQG : ⟪Q, x 6 - x 5⟫ < 0 := A52.fn F 3 6 5 (by decide) (by decide)
  have hQD : 0 < ⟪Q, x 4 - x 6⟫ := A52.fp F 3 4 6 (by decide) (by decide)
  have h8D : ⟪Q8, x 4 - x 6⟫ = 0 := A52.fz F 8 4 6 (by decide) (by decide)
  obtain ⟨Np, hNp⟩ : ∃ Np : ℝ³, Np = N - (⟪N, Z⟫ / ⟪Z, Z⟫) • Z := ⟨_, rfl⟩
  have hNpP : ∀ P : ℝ³, ⟪P, Np⟫ = ⟪P, N⟫ - (⟪N, Z⟫ / ⟪Z, Z⟫) * ⟪P, Z⟫ := by
    intro P; rw [hNp, inner_sub_right, real_inner_smul_right]
  have zNp : ⟪Z, Np⟫ = 0 := by
    rw [hNpP, real_inner_comm Z N]; field_simp; ring
  have zQ : ⟪Z, Q⟫ = 0 := by rw [real_inner_comm]; exact h3Z
  have NpQ : ⟪Np, Q⟫ = 0 := by
    rw [real_inner_comm, hNpP, hQN, h3Z]; ring
  have yZ : ⟪x 2 - x 5, Z⟫ = 0 := hyZ
  have JZ : ⟪x 6 - x 2, Z⟫ = 0 := by
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_left, hTZ, neg_zero]
  have GZ : ⟪x 6 - x 5, Z⟫ = 0 := by
    rw [show x 6 - x 5 = (x 6 - x 2) + (x 2 - x 5) by abel, inner_add_left, JZ, yZ]; ring
  have yNp : ⟪x 2 - x 5, Np⟫ = ⟪x 2 - x 5, N⟫ := by rw [hNpP, yZ]; ring
  have GNp : ⟪x 6 - x 5, Np⟫ = ⟪x 6 - x 5, N⟫ := by rw [hNpP, GZ]; ring
  have JNp : ⟪x 6 - x 2, Np⟫ = ⟪x 6 - x 2, N⟫ := by rw [hNpP, JZ]; ring
  have hPP : 0 < ⟪Np, Np⟫ := real_inner_self_pos.2 (by
    intro h0; rw [h0, inner_zero_right] at GNp; linarith)
  have hQQ : 0 < ⟪Q, Q⟫ := real_inner_self_pos.2 (by
    intro h0; rw [h0, inner_zero_left] at hQy; linarith)
  have dec := odec zNp zQ NpQ hzz hPP hQQ
  have hJN : ⟪x 6 - x 2, N⟫ < 0 := by
    rw [show x 6 - x 2 = (x 6 - x 5) - (x 2 - x 5) by abel, inner_sub_left]
    linarith
  have hJJ : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ := real_inner_self_pos.2 (by
    intro h0; rw [h0, inner_zero_left] at hJN; linarith)
  set JN := ⟪x 6 - x 2, N⟫ with hJNd
  set J3 := ⟪x 6 - x 2, Q⟫ with hJ3d
  refine closer5263 F hL (d1 := JN • Q - J3 • Np) (d2 := x 6 - x 2) hSZ ?_ ?_ ?_ ?_ ?_ h53
  · -- facet 3
    refine Or.inr ⟨by rw [← hQ, h3Z, neg_zero], Or.inl ?_⟩
    have QNp : ⟪Q, Np⟫ = 0 := by rw [real_inner_comm]; exact NpQ
    rw [← hQ, inner_sub_right, real_inner_smul_right, real_inner_smul_right, QNp]
    have := mul_neg_of_neg_of_pos hJN hQQ
    linarith
  · -- facet 8
    refine Or.inr ⟨by rw [← hQ8, h8Z, neg_zero], Or.inl ?_⟩
    rw [← hQ8, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    have a8 : ⟪Q8, Np⟫ = ⟪Q8, N⟫ := by rw [hNpP, h8Z]; ring
    have e1 := dec Q8 (x 4 - x 6)
    rw [h8D, h8Z] at e1
    have hDJ : ⟪x 4 - x 6, x 6 - x 2⟫ < 0 := by
      rcases hDT with hD | ⟨hT, hDN⟩
      · rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right]; linarith
      · have e2 := dec (x 4 - x 6) (x 6 - x 2)
        rw [JZ, JNp] at e2
        have hJ3 : J3 ≤ 0 := by
          rw [hJ3d, show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_left, real_inner_comm]
          linarith
        have hDNp : 0 < ⟪x 4 - x 6, Np⟫ := by
          rw [hNpP]
          have : 0 ≤ ⟪N, Z⟫ / ⟪Z, Z⟫ * ⟪x 4 - x 6, Z⟫ * (-1) := by
            have := mul_nonpos_of_nonneg_of_nonpos (div_pos hNZ hzz).le hDZ
            linarith
          linarith
        have t1 : ⟪x 4 - x 6, Np⟫ * (JN / ⟪Np, Np⟫) < 0 :=
          mul_neg_of_pos_of_neg hDNp (div_neg_of_neg_of_pos hJN hPP)
        have t2 : ⟪x 4 - x 6, Q⟫ * (J3 / ⟪Q, Q⟫) ≤ 0 := by
          have : 0 < ⟪x 4 - x 6, Q⟫ := by rw [real_inner_comm]; exact hQD
          exact mul_nonpos_of_nonneg_of_nonpos this.le (div_nonpos_of_nonpos_of_nonneg hJ3 hQQ.le)
        rw [e2]; simp only [zero_div, mul_zero, zero_add]; linarith
    have e2 := dec (x 4 - x 6) (x 6 - x 2)
    rw [JZ, JNp] at e2
    have hq : 0 < ⟪x 4 - x 6, Q⟫ / ⟪Q, Q⟫ := by
      rw [real_inner_comm]; exact div_pos hQD hQQ
    have hQD' : ⟪Q8, Q⟫ * (⟪x 4 - x 6, Q⟫ / ⟪Q, Q⟫) =
        -(⟪Q8, Np⟫ * (⟪x 4 - x 6, Np⟫ / ⟪Np, Np⟫)) := by
      linarith
    have key : (⟪x 4 - x 6, Q⟫ / ⟪Q, Q⟫) * (JN * ⟪Q8, Q⟫ - J3 * ⟪Q8, Np⟫) =
        -⟪Q8, Np⟫ * ⟪x 4 - x 6, x 6 - x 2⟫ := by
      rw [e2]
      have hJ3' : ⟪x 6 - x 2, Q⟫ = J3 := rfl
      rw [hJ3']
      linear_combination JN * hQD'
    have : (⟪x 4 - x 6, Q⟫ / ⟪Q, Q⟫) * (JN * ⟪Q8, Q⟫ - J3 * ⟪Q8, Np⟫) < 0 := by
      rw [key, a8]; linarith [mul_pos_of_neg_of_neg h8N hDJ]
    have h' : JN * ⟪Q8, Q⟫ - J3 * ⟪Q8, Np⟫ < 0 := neg_of_mul_neg_right this hq.le
    linarith
  · -- 5 -> 2
    refine Or.inr ⟨yZ, Or.inl ?_⟩
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, yNp]
    have eJ3 : J3 = ⟪x 6 - x 5, Q⟫ - ⟪x 2 - x 5, Q⟫ := by
      rw [hJ3d, ← inner_sub_left]; congr 1; abel
    have eJN : JN = ⟪x 6 - x 5, N⟫ - ⟪x 2 - x 5, N⟫ := by
      rw [hJNd, ← inner_sub_left]; congr 1; abel
    have c1 : ⟪x 2 - x 5, Q⟫ = ⟪Q, x 2 - x 5⟫ := real_inner_comm _ _
    have c2 : ⟪x 6 - x 5, Q⟫ = ⟪Q, x 6 - x 5⟫ := real_inner_comm _ _
    rw [eJ3, eJN, c1, c2]
    linarith [mul_pos_of_neg_of_neg hGN hQy, mul_nonneg (neg_nonneg.2 hQG.le) hyN]
  · -- 2 -> 6
    refine Or.inr ⟨JZ, Or.inr ⟨?_, hJJ⟩⟩
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, JNp]; ring
  · rw [show x 3 - x 6 = (x 3 - x 5) - (x 2 - x 5) - (x 6 - x 2) by abel, inner_sub_left,
      inner_sub_left, yZ, JZ]
    linarith

/-- sec. 2 on the positive branch when `D.T > 0` or `n3(T) >= 0`: the endpoint is empty. -/
theorem n8zero_close (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t)
    (hpos : 0 < ⟪x 2 - x 5, x 5 - x 0⟫) (hZ : N8Zero x F)
    (hDT : 0 < ⟪x 4 - x 6, x 2 - x 6⟫ ∨ 0 ≤ ⟪F.N 3, x 2 - x 6⟫) : False := by
  obtain ⟨h, hh, hNZ, h3Z, hyZ, hTZ, hDZ, h8Z⟩ := hZ
  have hS := PgTieP.sweepFacts_pge' PgAsm.pgYu F C hpos
  have hDN := dn_pos48 F C hpos
  have hMN := mn_neg F C hpos
  have h53 : 0 < ⟪x 3 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ := by
    have := hS.2.1 h hh; rw [inner_sub_left]; linarith
  have h8u : 0 < ⟪F.N 8, x 3 - x 5⟫ := A52.fp F 8 3 5 (by decide) (by decide)
  have h8N : ⟪F.N 8, x 5 - x 0⟫ < 0 := by
    have e : ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫ =
        ⟪F.N 8, x 3 - x 5⟫ + h * ⟪F.N 8, x 5 - x 0⟫ := by
      rw [inner_add_right, real_inner_smul_right]
    have : h * ⟪F.N 8, x 5 - x 0⟫ < 0 := by linarith
    exact neg_of_mul_neg_right this hh.le
  have hGN : ⟪x 6 - x 5, x 5 - x 0⟫ < 0 := by
    rw [show x 6 - x 5 = (x 4 - x 0) - (x 5 - x 0) - (x 4 - x 6) by abel, inner_sub_left,
      inner_sub_left]
    have := (real_inner_self_nonneg : 0 ≤ ⟪x 5 - x 0, x 5 - x 0⟫)
    linarith
  refine n8core F (h38_hnl C.hF) (hS.1 h hh) h53 hNZ h3Z hyZ hTZ hDZ h8Z h8N hpos.le hGN ?_
  rcases hDT with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, dn_pos48 F C hpos⟩

/-- **sec. 2** reduced to its hard subcase: `N8ZeroSplit` follows from the subcase `n3(T) < 0`. -/
def N8NegT : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PgCtx x F s t →
  0 < ⟪x 2 - x 5, x 5 - x 0⟫ → N8Zero x F → ⟪F.N 3, x 2 - x 6⟫ < 0 →
    Gen.SplitAny F ∨ Gen.LexAny F ∨ 0 < ⟪x 4 - x 6, x 2 - x 6⟫

theorem n8ZeroSplit_of (H : N8NegT) : A48.N8ZeroSplit := by
  intro x F s t C hpos hZ
  rcases le_or_gt 0 ⟪F.N 3, x 2 - x 6⟫ with h | h
  · exact (n8zero_close F C hpos hZ (Or.inr h)).elim
  · rcases H x F s t C hpos hZ h with h1 | h1 | h1
    · exact h1
    · exact (h38_hnl C.hF h1).elim
    · exact (n8zero_close F C hpos hZ (Or.inl h1)).elim

/-! ## sec. 2, the foot view `D0` (case `n3(T) < 0`) -/

theorem lp1 {a b c : ℝ} (h : 0 < a) : LexPos3 a b c := Or.inl h
theorem lp2 {a b c : ℝ} (h0 : a = 0) (h : 0 < b) : LexPos3 a b c := Or.inr ⟨h0, Or.inl h⟩
theorem lp3 {a b c : ℝ} (h0 : a = 0) (h1 : b = 0) (h : 0 < c) : LexPos3 a b c :=
  Or.inr ⟨h0, Or.inr ⟨h1, h⟩⟩

def c0234 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
def c05234 : ZMod 5 → Fin 7 := ![0, 5, 2, 3, 4]
def c01234 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
theorem c0234_inj : Function.Injective c0234 := by decide
theorem c05234_inj : Function.Injective c05234 := by decide
theorem c01234_inj : Function.Injective c01234 := by decide
theorem c0234_cyc : S0xCycUD s0x_S24 c0234 {2, 3, 6} {0, 1, 4, 5, 7, 8} := by decide +kernel
theorem c05234_cyc : S0xCycUD s0x_S24 c05234 {3, 6} {0, 1, 2, 4, 5, 7, 8} := by decide +kernel
theorem c01234_cyc : S0xCycUD s0x_S24 c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} := by decide +kernel

theorem lex_tri {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    LexPos3 a b c ∨ LexPos3 (-a) (-b) (-c) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact Or.inr (Or.inl (by linarith))
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · exact Or.inr (Or.inr ⟨by rw [ha, neg_zero], Or.inl (by linarith)⟩)
    · rcases lt_trichotomy c 0 with hc | hc | hc
      · exact Or.inr (Or.inr ⟨by rw [ha, neg_zero], Or.inr ⟨by rw [hb, neg_zero], by linarith⟩⟩)
      · exfalso; rcases h with h | h | h <;> contradiction
      · exact Or.inl (Or.inr ⟨ha, Or.inr ⟨hb, hc⟩⟩)
    · exact Or.inl (Or.inr ⟨ha, Or.inl hb⟩)
  · exact Or.inl (Or.inl ha)

theorem lex_nn {a b c : ℝ} (h : LexPos3 a b c) : 0 ≤ a := by
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.ge

/-- the foot-view closer: facets `1, 4, 5, 7, 8` down, `3, 6` up, `0` and `2` resolved by the lex view
(`0` up forces `2` up), depths `2 < 3 < 4 < 0 < 5` and (when `0` is up) `1 < 0`.  The rim is `0 2 3 4`,
`0 5 2 3 4` or `0 1 2 3 4`, unimodal. -/
theorem foot_close (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) {b d1 d2 : ℝ³}
    (f1 : LexPos3 (-⟪F.N 1, b⟫) (-⟪F.N 1, d1⟫) (-⟪F.N 1, d2⟫))
    (f4 : LexPos3 (-⟪F.N 4, b⟫) (-⟪F.N 4, d1⟫) (-⟪F.N 4, d2⟫))
    (f5 : LexPos3 (-⟪F.N 5, b⟫) (-⟪F.N 5, d1⟫) (-⟪F.N 5, d2⟫))
    (f7 : LexPos3 (-⟪F.N 7, b⟫) (-⟪F.N 7, d1⟫) (-⟪F.N 7, d2⟫))
    (f8 : LexPos3 (-⟪F.N 8, b⟫) (-⟪F.N 8, d1⟫) (-⟪F.N 8, d2⟫))
    (f3 : LexPos3 ⟪F.N 3, b⟫ ⟪F.N 3, d1⟫ ⟪F.N 3, d2⟫)
    (f6 : LexPos3 ⟪F.N 6, b⟫ ⟪F.N 6, d1⟫ ⟪F.N 6, d2⟫)
    (f0 : LexPos3 ⟪F.N 0, b⟫ ⟪F.N 0, d1⟫ ⟪F.N 0, d2⟫ ∨
      LexPos3 (-⟪F.N 0, b⟫) (-⟪F.N 0, d1⟫) (-⟪F.N 0, d2⟫))
    (f2 : LexPos3 ⟪F.N 2, b⟫ ⟪F.N 2, d1⟫ ⟪F.N 2, d2⟫ ∨
      LexPos3 (-⟪F.N 2, b⟫) (-⟪F.N 2, d1⟫) (-⟪F.N 2, d2⟫))
    (h02 : 0 ≤ ⟪F.N 0, b⟫ → 0 < ⟪F.N 2, b⟫)
    (h23 : LL x b d1 d2 2 3) (h34 : LL x b d1 d2 3 4) (h40 : LL x b d1 d2 4 0)
    (h05 : LL x b d1 d2 0 5) (h10 : 0 ≤ ⟪F.N 0, b⟫ → LL x b d1 d2 1 0) : False := by
  apply hL
  rcases f0 with u0 | d0
  · have h2 : 0 < ⟪F.N 2, b⟫ := h02 (lex_nn u0)
    refine gen_closer F c01234 (by norm_num) c01234_inj _ _ c01234_cyc b d1 d2 ?_ ?_
      [(1, 0), (2, 3), (3, 4), (4, 0)] ?_ (by decide)
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact u0
      · exact Or.inl h2
      · exact f3
      · exact f6
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact f1
      · exact f4
      · exact f5
      · exact f7
      · exact f8
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact h10 (lex_nn u0)
      · exact h23
      · exact h34
      · exact h40
  · rcases f2 with u2 | d2'
    · refine gen_closer F c0234 (by norm_num) c0234_inj _ _ c0234_cyc b d1 d2 ?_ ?_
        [(1, 2), (2, 3), (3, 0)] ?_ (by decide)
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact u2
        · exact f3
        · exact f6
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        · exact d0
        · exact f1
        · exact f4
        · exact f5
        · exact f7
        · exact f8
      · intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact h23
        · exact h34
        · exact h40
    · refine gen_closer F c05234 (by norm_num) c05234_inj _ _ c05234_cyc b d1 d2 ?_ ?_
        [(2, 3), (3, 4), (4, 0), (0, 1)] ?_ (by decide)
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact f3
        · exact f6
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact d0
        · exact f1
        · exact d2'
        · exact f4
        · exact f5
        · exact f7
        · exact f8
      · intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact h23
        · exact h34
        · exact h40
        · exact h05

/-- `L > 0 > K`, `L = -w K` on `PgCtx` (the proof of `A38.fend_of`, from `H38Facts`). -/
theorem pg_LK (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t) :
    Kc F < 0 ∧ 0 < Lc F ∧ Lc F = -(omega3 x) * Kc F := by
  have hCR := h38_dom C.hF
  have hq1 := C.hq1
  have hs : 0 < s := h38_hs C.hF
  obtain ⟨-, c1, -⟩ := A38.coords_comb' F hCR
  obtain ⟨-, hb, -⟩ := yf_pos' F 4 (by decide)
  obtain ⟨-, he, -⟩ := yf_pos' F 5 (by decide)
  have he1 : Yf x 5 1 < 1 := by nlinarith [mul_pos hs hb, C.ht1]
  obtain ⟨e1, e2⟩ := Kc_eqs F
  have hwp := w_mul_p F
  have hrd := A38.rd_pf_yf' F
  have hp := p_pos F
  have hw := w_pos hCR
  have hKL : Lc F = -(omega3 x) * Kc F := by
    have hr' : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
    have : Yf x 3 0 * (Lc F + omega3 x * Kc F) = 0 := by
      linear_combination e1 - Kc F * hr' - hq1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have hK : Kc F < 0 := by
    have key : (Yf x 3 2 * Yf x 5 0 - Yf x 3 0 * Yf x 5 2) * Kc F =
        Yf x 5 0 * (1 - Yf x 3 1) - Yf x 3 0 * (1 - Yf x 5 1) := by
      linear_combination Yf x 5 0 * e1 - Yf x 3 0 * e2
    rw [hq1] at key
    by_contra hK0; push Not at hK0
    nlinarith [mul_nonneg hrd.le hK0, mul_pos hp (sub_pos.2 he1)]
  refine ⟨hK, ?_, hKL⟩
  rw [hKL]; nlinarith [mul_pos hw (neg_pos.2 hK)]

/-- the facet values on `D0 = D + delta v` in the frame `(x0 - x1, x2 - x1, x6 - x1)`. -/
theorem nD0 (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (δ : ℝ) :
    ⟪F.N k, (x 4 - x 6) + δ • (x 3 - x 4)⟫ =
      ((1 - δ) * Yf x 4 0 + δ * Yf x 3 0) * (F.f k (x 0) - F.f k (x 1)) +
      ((1 - δ) * Yf x 4 1 + δ * Yf x 3 1) * (F.f k (x 2) - F.f k (x 1)) +
      ((1 - δ) * (Yf x 4 2 - 1) + δ * (Yf x 3 2 - 1)) * (F.f k (x 6) - F.f k (x 1)) := by
  rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub]
  have e3 := f_expand F k 3
  have e4 := f_expand F k 4
  linear_combination (1 - δ) * e4 + δ * e3

/-- `n6(D) > 0` (Astra A48 sec. 2: `n6(D) = b + L [a - (c-1)/w]`, with facet 7 for `a w > c - 1`). -/
theorem n6D_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t) :
    0 < ⟪F.N 6, x 4 - x 6⟫ := by
  obtain ⟨hK, hLp, hKL⟩ := pg_LK F C
  have e3 := f_expand F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
  have f74 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have e4 := f_expand F 7 4
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e4
  have c7 := c7_pos F
  have hwp := w_mul_p F
  have hq1 := C.hq1
  have hp := p_pos F
  obtain ⟨ha, hb, -⟩ := yf_pos' F 4 (by decide)
  -- `d7 = f7(x0) - f7(x1) = -w c7`
  have d7 : Yf x 3 0 * (F.f 7 (x 0) - F.f 7 (x 1) + omega3 x * (-F.f 7 (x 1))) = 0 := by
    linear_combination -e3 - F.f 7 (x 1) * hwp
  have d7' : F.f 7 (x 0) - F.f 7 (x 1) = -(omega3 x) * (-F.f 7 (x 1)) := by
    rcases mul_eq_zero.1 d7 with h | h
    · exact absurd h hp.ne'
    · linarith
  -- `w a > b + c - 1`
  have hwa : Yf x 4 1 + Yf x 4 2 - 1 < omega3 x * Yf x 4 0 := by
    rw [d7'] at e4
    have eq : F.f 7 (x 4) = (-F.f 7 (x 1)) * (Yf x 4 1 + Yf x 4 2 - 1 - omega3 x * Yf x 4 0) := by
      linear_combination e4
    have : (-F.f 7 (x 1)) * (Yf x 4 1 + Yf x 4 2 - 1 - omega3 x * Yf x 4 0) < 0 := by
      rw [← eq]; exact f74
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg c7.le (sub_nonneg.2 hc)]
  have c6 := c6_pos F
  have hk' : F.f 6 (x 1) ≠ 0 := (neg_pos.1 c6).ne
  have hL : F.f 6 (x 0) - F.f 6 (x 1) = Lc F * (-F.f 6 (x 1)) := by
    unfold Lc; field_simp
  have hKc : F.f 6 (x 6) - F.f 6 (x 1) = Kc F * (-F.f 6 (x 1)) := by
    unfold Kc; field_simp
  have e6 : ⟪F.N 6, x 4 - x 6⟫ = (-F.f 6 (x 1)) *
      (Yf x 4 1 - Kc F * (omega3 x * Yf x 4 0 - Yf x 4 2 + 1)) := by
    rw [F.inner_sub]
    have e64 := f_expand F 6 4
    rw [F.zero 6 2 (by decide)] at e64
    linear_combination e64 + Yf x 4 0 * hL + (Yf x 4 2 - 1) * hKc + Yf x 4 0 * (-F.f 6 (x 1)) * hKL
  rw [e6]
  apply mul_pos c6
  nlinarith [mul_pos (neg_pos.2 hK) (show 0 < omega3 x * Yf x 4 0 - Yf x 4 2 + 1 by linarith)]

/-- `n0(D0) >= 0` (`gamma <= 0`) forces `n2(D0) > 0`. -/
theorem n2D0_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t) (δ : ℝ) (h0 : 0 ≤ δ)
    (h1 : δ < 1) (hn0 : 0 ≤ ⟪F.N 0, (x 4 - x 6) + δ • (x 3 - x 4)⟫) :
    0 < ⟪F.N 2, (x 4 - x 6) + δ • (x 3 - x 4)⟫ := by
  have e0 := nD0 F 0 δ
  have e2 := nD0 F 2 δ
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e0
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e2
  have f06 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have f21 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have f23 : F.f 2 (x 3) < 0 := F.neg 2 3 (by decide)
  have e3 := f_expand F 2 3
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), C.hq1] at e3
  obtain ⟨p0, -, r0⟩ := yf_pos' F 3 (by decide)
  obtain ⟨a0, b0, -⟩ := yf_pos' F 4 (by decide)
  have hg : (1 - δ) * (Yf x 4 2 - 1) + δ * (Yf x 3 2 - 1) ≤ 0 := by
    simp only [sub_zero] at e0; nlinarith
  have hC : F.f 2 (x 6) - F.f 2 (x 1) < 0 := by
    have : Yf x 3 2 * (F.f 2 (x 6) - F.f 2 (x 1)) < 0 := by nlinarith [mul_pos p0 (neg_pos.2 f21)]
    exact neg_of_mul_neg_right this r0.le
  rw [e2, C.hq1]
  have hα : 0 < (1 - δ) * Yf x 4 0 + δ * Yf x 3 0 := by nlinarith [mul_pos (sub_pos.2 h1) a0]
  have hβ : 0 < (1 - δ) * Yf x 4 1 + δ * 1 := by nlinarith [mul_pos (sub_pos.2 h1) b0]
  nlinarith [mul_pos hα (neg_pos.2 f21), mul_pos hβ (neg_pos.2 f21), mul_nonneg_of_nonpos_of_nonpos hg hC.le]

theorem f7_d (F : S0xFac 9 s0x_S24 x) :
    F.f 7 (x 0) - F.f 7 (x 1) = -(omega3 x) * (-F.f 7 (x 1)) := by
  have e3 := f_expand F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e3
  have hwp := w_mul_p F
  have hp := p_pos F
  have d7 : Yf x 3 0 * (F.f 7 (x 0) - F.f 7 (x 1) + omega3 x * (-F.f 7 (x 1))) = 0 := by
    linear_combination -e3 - F.f 7 (x 1) * hwp
  rcases mul_eq_zero.1 d7 with h | h
  · exact absurd h hp.ne'
  · linarith

set_option maxHeartbeats 1000000 in
/-- the depth `1 < 0` at the foot view when `n0(D0) >= 0` (Astra A48 sec. 2: `p beta < alpha` from facets
7 and 8, then the crown `R.b' >= 0` and `OB1`). -/
theorem AD0_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t) (δ : ℝ) (h0 : 0 ≤ δ)
    (h1 : δ < 1) (hn0 : 0 ≤ ⟪F.N 0, (x 4 - x 6) + δ • (x 3 - x 4)⟫)
    (hn7 : ⟪F.N 7, (x 4 - x 6) + δ • (x 3 - x 4)⟫ < 0)
    (hn8 : ⟪F.N 8, (x 4 - x 6) + δ • (x 3 - x 4)⟫ = 0) :
    0 < ⟪x 0 - x 1, (x 4 - x 6) + δ • (x 3 - x 4)⟫ := by
  have hq1 := C.hq1
  have hCR := h38_dom C.hF
  have hr := h38_hr C.hF
  have hO1 : OB1 x := hCR.1
  have hi := gI_nn hO1
  have hj := gJ_nn hO1
  have hk := gK_nn hO1
  have hG := gG_pos F
  have hw := w_pos hCR
  have hwp := w_mul_p F
  rw [hq1] at hwp
  obtain ⟨p0, -, r0⟩ := yf_pos' F 3 (by decide)
  obtain ⟨a0, b0, -⟩ := yf_pos' F 4 (by decide)
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (1 - δ) * Yf x 4 0 + δ * Yf x 3 0 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (1 - δ) * Yf x 4 1 + δ * Yf x 3 1 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (1 - δ) * (Yf x 4 2 - 1) + δ * (Yf x 3 2 - 1) := ⟨_, rfl⟩
  have αp : 0 < α := by rw [hα]; linarith only [mul_pos (sub_pos.2 h1) a0, mul_nonneg h0 p0.le]
  -- `gamma <= 0`
  have e0 := nD0 F 0 δ
  rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide), ← hα, ← hβ, ← hγ] at e0
  have f06 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have γn : γ ≤ 0 := by
    simp only [sub_zero, mul_zero, zero_add] at e0
    have hγf : 0 ≤ γ * F.f 0 (x 6) := by linarith only [e0, hn0]
    exact nonpos_of_mul_nonneg_left hγf f06
  -- facet 7: `beta + gamma < w alpha`
  have e7 := nD0 F 7 δ
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide), f7_d F, ← hα, ← hβ, ← hγ] at e7
  have c7 := c7_pos F
  have h7' : β + γ - omega3 x * α < 0 := by
    have : (-F.f 7 (x 1)) * (β + γ - omega3 x * α) < 0 := by
      have : ⟪F.N 7, (x 4 - x 6) + δ • (x 3 - x 4)⟫ = (-F.f 7 (x 1)) * (β + γ - omega3 x * α) := by
        rw [e7]; ring
      rw [← this]; exact hn7
    exact neg_of_mul_neg_right this c7.le
  -- facet 8: `p beta < alpha`
  have e8 := nD0 F 8 δ
  rw [F.zero 8 6 (by decide), ← hα, ← hβ, ← hγ, hn8] at e8
  have e83 := f_expand F 8 3
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide), hq1] at e83
  have c8 : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have f82 : F.f 8 (x 2) < 0 := F.neg 8 2 (by decide)
  -- `Q = P0 + w c8`, `p Q = c8 - P1 > 0`
  have hQ : Yf x 3 0 * ((F.f 8 (x 0) - F.f 8 (x 1)) + omega3 x * (-F.f 8 (x 1))) =
      -F.f 8 (x 2) := by
    linear_combination -e83 - F.f 8 (x 1) * hwp
  have Qp : 0 < (F.f 8 (x 0) - F.f 8 (x 1)) + omega3 x * (-F.f 8 (x 1)) := by
    have : 0 < Yf x 3 0 * ((F.f 8 (x 0) - F.f 8 (x 1)) + omega3 x * (-F.f 8 (x 1))) := by
      rw [hQ]; exact neg_pos.2 f82
    exact pos_of_mul_pos_right this p0.le
  have pβ : Yf x 3 0 * β < α := by
    have k1 : (-F.f 8 (x 1)) * (β + γ - omega3 x * α) < 0 := mul_neg_of_pos_of_neg c8 h7'
    have k2 : ((F.f 8 (x 0) - F.f 8 (x 1)) + omega3 x * (-F.f 8 (x 1))) * (Yf x 3 0 * β - α) < 0 := by
      have : ((F.f 8 (x 0) - F.f 8 (x 1)) + omega3 x * (-F.f 8 (x 1))) * (Yf x 3 0 * β - α) =
          (-F.f 8 (x 1)) * (β + γ - omega3 x * α) := by
        linear_combination β * hQ + e8
      rw [this]; exact k1
    exact sub_neg.1 (neg_of_mul_neg_right k2 Qp.le)
  -- the vector `D0 = alpha A + beta B + gamma C`
  have hv : (x 4 - x 6) + δ • (x 3 - x 4) =
      α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1) := by
    rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel,
      show x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) by abel, hxY F 4, hxY F 3, hα, hβ, hγ]
    module
  -- the crown `R.b' >= 0`
  have hcr := (A11.crown_data_of_rgt1 hCR hr).2.2.2.1.2.1
  have hR : 0 ≤ ⟪x 3 - x 2, C2E9.bE9 x⟫ := by rw [inner_sub_left]; linarith only [hcr]
  have hR' : x 3 - x 2 = Yf x 3 0 • (x 0 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hxY F 3, hq1]; module
  have hb' : C2E9.bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [C2E9.bE9, T24.HC.capView, one_smul, zero_smul, add_zero]
  rw [hR', hb'] at hR
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at hR
  rw [hv]
  simp only [inner_add_right, real_inner_smul_right]
  have cAB : ⟪x 0 - x 1, x 2 - x 1⟫ = -gI x := by simp only [gI]; ring
  have cAC : ⟪x 0 - x 1, x 6 - x 1⟫ = -gJ x := by simp only [gJ]; ring
  have cCA : ⟪x 6 - x 1, x 0 - x 1⟫ = -gJ x := by rw [real_inner_comm]; simp only [gJ]; ring
  have cCB : ⟪x 6 - x 1, x 2 - x 1⟫ = -gK x := by rw [real_inner_comm]; simp only [gK]; ring
  have cAA : ⟪x 0 - x 1, x 0 - x 1⟫ = gG x := rfl
  rw [cAB, cAC, cAA]
  rw [cAB, cCA, cCB, cAA] at hR
  -- `p G >= r i`, then `r (p G - i) >= (r - 1) p G > 0`
  have hpG : Yf x 3 2 * gI x ≤ Yf x 3 0 * gG x := by
    linarith only [hR, congrArg ((gI x) * ·) hwp, mul_nonneg r0.le hj, mul_nonneg (mul_nonneg r0.le hw.le) hk]
  have s1 : 0 < Yf x 3 0 * gG x - gI x := by
    apply pos_of_mul_pos_right (a := Yf x 3 2) _ r0.le
    linarith only [hpG, mul_pos (sub_pos.2 hr) (mul_pos p0 hG)]
  have s2 : Yf x 3 0 * (α * gG x - β * gI x) > 0 := by
    linarith only [mul_pos αp s1, mul_nonneg hi (sub_nonneg.2 pβ.le)]
  have s3 : 0 < α * gG x - β * gI x := pos_of_mul_pos_right s2 p0.le
  linarith only [s3, mul_nonneg_of_nonpos_of_nonpos γn (neg_nonpos.2 hj)]

set_option maxHeartbeats 2000000 in
/-- **sec. 2, the foot argument**: on the `n8(Z) = 0` endpoint, `D.T > 0`.  Proof: `Z` is a positive
multiple of `v = x3 - x4`; with `D0 = D + delta v` the foot of `6` on the line `34`, `D.T = |D0|^2 - R.D0`;
if `R.D0 > 0` the view `D0` (lex-perturbed) closes the rim `0 2 3 4`, `0 5 2 3 4` or `0 1 2 3 4`.
The facet-6 sign is `n6D_pos`; on `n0(D0) >= 0` facet 2 is up (`n2D0_pos`) and `1 < 0` (`AD0_pos`). -/
theorem n8zero_dt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t)
    (hpos : 0 < ⟪x 2 - x 5, x 5 - x 0⟫) (hZ : N8Zero x F) :
    0 < ⟪x 4 - x 6, x 2 - x 6⟫ := by
  obtain ⟨h, hh, hNZ, h3Z, hyZ, hTZ, hDZ, h8Z⟩ := hZ
  have n6D := n6D_pos F C
  have hS := PgTieP.sweepFacts_pge' PgAsm.pgYu F C hpos
  have hL := h38_hnl C.hF
  have hDN := dn_pos48 F C hpos
  have hs := h38_hs C.hF
  have ht1 := C.ht1
  have hx3 := h38_hx3 C.hF
  have huZ : 0 < ⟪x 3 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ := by
    have := hS.2.1 h hh; rw [inner_sub_left]; linarith only [this]
  have h8u : 0 < ⟪F.N 8, x 3 - x 5⟫ := A52.fp F 8 3 5 (by decide) (by decide)
  have h8M : 0 < ⟪F.N 8, x 4 - x 0⟫ := A52.fp F 8 4 0 (by decide) (by decide)
  have h8v : ⟪F.N 8, x 3 - x 4⟫ = 0 := A52.fz F 8 3 4 (by decide) (by decide)
  have h8N : ⟪F.N 8, x 5 - x 0⟫ < 0 := by
    have e : ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫ =
        ⟪F.N 8, x 3 - x 5⟫ + h * ⟪F.N 8, x 5 - x 0⟫ := by
      rw [inner_add_right, real_inner_smul_right]
    have : h * ⟪F.N 8, x 5 - x 0⟫ < 0 := by linarith only [e, h8Z, h8u]
    exact neg_of_mul_neg_right this hh.le
  have ev : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hx3]; module
  have eu : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hx3]; module
  have iv : ∀ w : ℝ³, ⟪w, x 3 - x 4⟫ = (s - 1) * ⟪w, x 4 - x 0⟫ + t * ⟪w, x 5 - x 0⟫ := by
    intro w; rw [ev, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have iZ : ∀ w : ℝ³, ⟪w, (x 3 - x 5) + h • (x 5 - x 0)⟫ =
      s * ⟪w, x 4 - x 0⟫ + (t - 1 + h) * ⟪w, x 5 - x 0⟫ := by
    intro w; rw [inner_add_right, real_inner_smul_right, eu, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]; ring
  have e1 := iv (F.N 8); rw [h8v] at e1
  have e2 := iZ (F.N 8); rw [h8Z] at e2
  have hs1 : 1 < s := by
    by_contra hc; push Not at hc
    linarith only [e1, mul_nonneg (sub_nonneg.2 hc) h8M.le, mul_pos (show (0:ℝ) < t by linarith) (neg_pos.2 h8N)]
  have key : ((t - 1 + h) * (s - 1) - s * t) * ⟪F.N 8, x 5 - x 0⟫ = 0 := by
    linear_combination s * e1 - (s - 1) * e2
  have key2 : (t - 1 + h) * (s - 1) = s * t := by
    exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_right h8N.ne)
  have hZv : ∀ w : ℝ³, (s - 1) * ⟪w, (x 3 - x 5) + h • (x 5 - x 0)⟫ = s * ⟪w, x 3 - x 4⟫ := by
    intro w; rw [iZ, iv]; linear_combination ⟪w, x 5 - x 0⟫ * key2
  have hs10 : 0 < s - 1 := by linarith
  -- signs along `v`
  have Dv : ⟪x 4 - x 6, x 3 - x 4⟫ ≤ 0 := by
    have := hZv (x 4 - x 6)
    apply nonpos_of_mul_nonpos_right _ hs
    rw [← this]
    exact mul_nonpos_of_nonneg_of_nonpos hs10.le hDZ
  have uv : 0 < ⟪x 3 - x 5, x 3 - x 4⟫ := by
    have := hZv (x 3 - x 5)
    have : 0 < s * ⟪x 3 - x 5, x 3 - x 4⟫ := by rw [← this]; exact mul_pos hs10 huZ
    exact pos_of_mul_pos_right this hs.le
  have Nv : 0 < ⟪x 5 - x 0, x 3 - x 4⟫ := by
    have := hZv (x 5 - x 0)
    have : 0 < s * ⟪x 5 - x 0, x 3 - x 4⟫ := by rw [← this]; exact mul_pos hs10 hNZ
    exact pos_of_mul_pos_right this hs.le
  have yv : ⟪x 2 - x 5, x 3 - x 4⟫ = 0 := by
    have := hZv (x 2 - x 5); rw [hyZ, mul_zero] at this
    rcases mul_eq_zero.1 this.symm with h0 | h0
    · linarith
    · exact h0
  have Tv : ⟪x 2 - x 6, x 3 - x 4⟫ = 0 := by
    have := hZv (x 2 - x 6); rw [hTZ, mul_zero] at this
    rcases mul_eq_zero.1 this.symm with h0 | h0
    · linarith
    · exact h0
  have vv : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ := real_inner_self_pos.2 (by
    intro h0; rw [h0, inner_zero_right] at uv; linarith)
  have Sv : ⟪x 3 - x 6, x 3 - x 4⟫ = ⟪x 3 - x 5, x 3 - x 4⟫ := by
    rw [show x 3 - x 6 = (x 3 - x 5) - (x 2 - x 5) + (x 2 - x 6) by abel, inner_add_left,
      inner_sub_left, yv, Tv]; ring
  have DvS : ⟪x 4 - x 6, x 3 - x 4⟫ = ⟪x 3 - x 6, x 3 - x 4⟫ - ⟪x 3 - x 4, x 3 - x 4⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  -- the foot
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = -⟪x 4 - x 6, x 3 - x 4⟫ / ⟪x 3 - x 4, x 3 - x 4⟫ := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact div_nonneg (by linarith) vv.le
  have hδ1 : δ < 1 := by rw [hδ, div_lt_one vv]; linarith
  have hδv : δ * ⟪x 3 - x 4, x 3 - x 4⟫ + ⟪x 4 - x 6, x 3 - x 4⟫ = 0 := by
    rw [hδ]; field_simp; ring
  obtain ⟨D0, hD0⟩ : ∃ D0 : ℝ³, D0 = (x 4 - x 6) + δ • (x 3 - x 4) := ⟨_, rfl⟩
  have fD0 : ∀ w : ℝ³, ⟪w, D0⟫ = (1 - δ) * ⟪w, x 4 - x 6⟫ + δ * ⟪w, x 3 - x 6⟫ := by
    intro w
    rw [hD0, show x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) by abel]
    simp only [inner_add_right, inner_sub_right, real_inner_smul_right]; ring
  have vD0 : ⟪x 3 - x 4, D0⟫ = 0 := by
    rw [hD0, inner_add_right, real_inner_smul_right, real_inner_comm (x 4 - x 6)]; linarith
  have ND0 : 0 < ⟪x 5 - x 0, D0⟫ := by
    rw [hD0, inner_add_right, real_inner_smul_right]
    have c1 : ⟪x 5 - x 0, x 4 - x 6⟫ = ⟪x 4 - x 6, x 5 - x 0⟫ := real_inner_comm _ _
    rw [c1]; exact add_pos_of_pos_of_nonneg hDN (mul_nonneg hδ0 Nv.le)
  have MD0 : ⟪x 4 - x 0, D0⟫ < 0 := by
    have e := iv D0
    rw [real_inner_comm (x 3 - x 4) D0, vD0, real_inner_comm (x 4 - x 0) D0,
      real_inner_comm (x 5 - x 0) D0] at e
    have : (s - 1) * ⟪x 4 - x 0, D0⟫ < 0 := by linarith only [e, mul_pos (show 0 < t by linarith only [ht1]) ND0]
    exact neg_of_mul_neg_right this hs10.le
  have D0D0 : 0 < ⟪D0, D0⟫ := real_inner_self_pos.2 (by
    intro h0; rw [h0, inner_zero_right] at ND0; linarith)
  -- `D.T = |D0|^2 - R.D0`
  have eDT : ⟪x 4 - x 6, x 2 - x 6⟫ = ⟪D0, D0⟫ - ⟪x 3 - x 2, D0⟫ := by
    have e : D0 - (x 3 - x 2) = (x 2 - x 6) + (δ - 1) • (x 3 - x 4) := by rw [hD0]; module
    rw [← inner_sub_left, e, inner_add_left, real_inner_smul_left, vD0, hD0, inner_add_right,
      real_inner_smul_right, Tv, real_inner_comm]; ring
  by_contra hDT; push Not at hDT
  have RD0 : 0 < ⟪x 3 - x 2, D0⟫ := by linarith only [eDT, hDT, D0D0]
  -- the facet values at `D0`
  have g1 : ⟪F.N 1, D0⟫ < 0 := by
    rw [fD0]
    exact add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg (sub_pos.2 hδ1) (A52.fn F 1 4 6 (by decide) (by decide)))
      (mul_nonpos_of_nonneg_of_nonpos hδ0 (A52.fn F 1 3 6 (by decide) (by decide)).le)
  have g5 : ⟪F.N 5, D0⟫ < 0 := by
    rw [fD0]
    exact add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg (sub_pos.2 hδ1) (A52.fn F 5 4 6 (by decide) (by decide)))
      (mul_nonpos_of_nonneg_of_nonpos hδ0 (A52.fn F 5 3 6 (by decide) (by decide)).le)
  have g7 : ⟪F.N 7, D0⟫ < 0 := by
    rw [fD0, A52.fz F 7 3 6 (by decide) (by decide)]
    simp only [mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg (sub_pos.2 hδ1) (A52.fn F 7 4 6 (by decide) (by decide))
  have g3 : 0 < ⟪F.N 3, D0⟫ := by
    rw [fD0]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.2 hδ1) (A52.fp F 3 4 6 (by decide) (by decide)))
      (mul_nonneg hδ0 (A52.fp F 3 3 6 (by decide) (by decide)).le)
  have g6 : 0 < ⟪F.N 6, D0⟫ := by
    rw [fD0]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hδ1) n6D)
      (mul_nonneg hδ0 (A52.fp F 6 3 6 (by decide) (by decide)).le)
  have g8 : ⟪F.N 8, D0⟫ = 0 := by
    rw [fD0, A52.fz F 8 4 6 (by decide) (by decide), A52.fz F 8 3 6 (by decide) (by decide)]; ring
  have g4 : ⟪F.N 4, D0⟫ = δ * ⟪F.N 4, x 3 - x 6⟫ := by
    rw [fD0, A52.fz F 4 4 6 (by decide) (by decide)]; ring
  have n4S : ⟪F.N 4, x 3 - x 6⟫ < 0 := A52.fn F 4 3 6 (by decide) (by decide)
  have n0M : ⟪F.N 0, x 4 - x 0⟫ < 0 := A52.fn F 0 4 0 (by decide) (by decide)
  have n2M : ⟪F.N 2, x 4 - x 0⟫ < 0 := A52.fn F 2 4 0 (by decide) (by decide)
  have n4M : ⟪F.N 4, x 4 - x 0⟫ = 0 := A52.fz F 4 4 0 (by decide) (by decide)
  -- `M'`: the part of `M` orthogonal to `D0`
  obtain ⟨M', hM'⟩ : ∃ M' : ℝ³, M' = (x 4 - x 0) - (⟪x 4 - x 0, D0⟫ / ⟪D0, D0⟫) • D0 := ⟨_, rfl⟩
  have fM : ∀ w : ℝ³, ⟪w, M'⟫ = ⟪w, x 4 - x 0⟫ - (⟪x 4 - x 0, D0⟫ / ⟪D0, D0⟫) * ⟪w, D0⟫ := by
    intro w; rw [hM', inner_sub_right, real_inner_smul_right]
  have h02' : 0 ≤ ⟪F.N 0, D0⟫ → 0 < ⟪F.N 2, D0⟫ := by
    rw [hD0]; exact n2D0_pos F C δ hδ0 hδ1
  have hA' : 0 ≤ ⟪F.N 0, D0⟫ → 0 < ⟪x 0 - x 1, D0⟫ := by
    have g7' := g7
    have g8' := g8
    rw [hD0] at g7' g8' ⊢
    exact fun h0 => AD0_pos F C δ hδ0 hδ1 h0 g7' g8'
  have l23 : ∀ d d' : ℝ³, LL x D0 d d' 2 3 := fun _ _ => A52.llG (Or.inl RD0)
  have l40 : ∀ d d' : ℝ³, LL x D0 d d' 4 0 := fun _ _ => A52.llG (v := 4) (w := 0) (Or.inl (by
    rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left]; linarith))
  have l05 : ∀ d d' : ℝ³, LL x D0 d d' 0 5 := fun _ _ => A52.llG (Or.inl ND0)
  have v43 : ⟪x 4 - x 3, D0⟫ = 0 := by
    rw [show x 4 - x 3 = -(x 3 - x 4) by abel, inner_neg_left, vD0, neg_zero]
  rcases hδ0.lt_or_eq with hδp | hδz
  · -- `delta > 0`: lex view `(D0, -(Q8 + v), -M')`
    have Q8ne : 0 < ⟪F.N 8, F.N 8⟫ := real_inner_self_pos.2 (by
      intro h0; rw [h0, inner_zero_left] at h8M; linarith)
    refine foot_close F hL (b := D0) (d1 := -(F.N 8 + (x 3 - x 4))) (d2 := -M')
      (lp1 (neg_pos.2 g1)) (lp1 (by rw [g4]; linarith only [mul_pos hδp (neg_pos.2 n4S)]))
      (lp1 (neg_pos.2 g5)) (lp1 (neg_pos.2 g7)) (lp2 (by rw [g8, neg_zero]) ?_) (lp1 g3) (lp1 g6)
      ?_ ?_ h02' (l23 _ _) ?_ (l40 _ _) (l05 _ _) (fun h0 => A52.llG (Or.inl (hA' h0)))
    · rw [inner_neg_right, neg_neg, inner_add_right, h8v]; linarith
    · by_cases h0 : ⟪F.N 0, D0⟫ = 0
      · refine lex_tri (Or.inr (Or.inr ?_))
        rw [inner_neg_right, fM, h0]; intro hc; linarith
      · exact lex_tri (Or.inl h0)
    · by_cases h0 : ⟪F.N 2, D0⟫ = 0
      · refine lex_tri (Or.inr (Or.inr ?_))
        rw [inner_neg_right, fM, h0]; intro hc; linarith
      · exact lex_tri (Or.inl h0)
    · refine A52.llG (Or.inr ⟨v43, Or.inl ?_⟩)
      rw [show x 4 - x 3 = -(x 3 - x 4) by abel, inner_neg_left, inner_neg_right, neg_neg,
        inner_add_right, real_inner_comm (F.N 8), h8v]
      linarith
  · -- `delta = 0`: lex view `(D0, -M', -Q4)`
    have Dv0 : ⟪x 4 - x 6, x 3 - x 4⟫ = 0 := by rw [← hδz] at hδv; linarith
    have g4' : ⟪F.N 4, D0⟫ = 0 := by rw [g4, ← hδz, zero_mul]
    have Q4ne : 0 < ⟪F.N 4, F.N 4⟫ := real_inner_self_pos.2 (by
      intro h0; rw [h0, inner_zero_left] at n4S; linarith)
    have vM : 0 < ⟪x 3 - x 4, x 4 - x 0⟫ := by
      have e : ⟪x 3 - x 4, x 4 - x 0⟫ = ⟪x 3 - x 4, x 4 - x 6⟫ +
          (⟪x 3 - x 4, x 2 - x 5⟫ - ⟪x 3 - x 4, x 2 - x 6⟫) + ⟪x 3 - x 4, x 5 - x 0⟫ := by
        rw [show x 4 - x 0 = (x 4 - x 6) + ((x 2 - x 5) - (x 2 - x 6)) + (x 5 - x 0) by abel,
          inner_add_right, inner_add_right, inner_sub_right (x 3 - x 4) (x 2 - x 5)]
      rw [e, real_inner_comm (x 4 - x 6), Dv0, real_inner_comm (x 2 - x 5), yv,
        real_inner_comm (x 2 - x 6), Tv, real_inner_comm (x 5 - x 0)]
      linarith
    refine foot_close F hL (b := D0) (d1 := -M') (d2 := -F.N 4)
      (lp1 (neg_pos.2 g1)) (lp3 (by rw [g4', neg_zero]) ?_ ?_)
      (lp1 (neg_pos.2 g5)) (lp1 (neg_pos.2 g7)) (lp2 (by rw [g8, neg_zero]) ?_) (lp1 g3) (lp1 g6)
      ?_ ?_ h02' (l23 _ _) ?_ (l40 _ _) (l05 _ _) (fun h0 => A52.llG (Or.inl (hA' h0)))
    · rw [inner_neg_right, neg_neg, fM, n4M, g4']; ring
    · rw [inner_neg_right, neg_neg]; exact Q4ne
    · rw [inner_neg_right, neg_neg, fM, g8]; linarith
    · by_cases h0 : ⟪F.N 0, D0⟫ = 0
      · refine lex_tri (Or.inr (Or.inl ?_))
        rw [inner_neg_right, fM, h0]; intro hc; linarith
      · exact lex_tri (Or.inl h0)
    · by_cases h0 : ⟪F.N 2, D0⟫ = 0
      · refine lex_tri (Or.inr (Or.inl ?_))
        rw [inner_neg_right, fM, h0]; intro hc; linarith
      · exact lex_tri (Or.inl h0)
    · refine A52.llG (Or.inr ⟨v43, Or.inl ?_⟩)
      rw [show x 4 - x 3 = -(x 3 - x 4) by abel, inner_neg_left, inner_neg_right, neg_neg, fM, vD0]
      linarith

/-! ## sec. 3: frame coordinates -/

/-- a frame combination. -/
def cb (y u N : ℝ³) (p : ℝ × ℝ × ℝ) : ℝ³ := p.1 • y + p.2.1 • u + p.2.2 • N

/-- the inner product in frame coordinates. -/
def ipw (Y2 U2 N2 : ℝ) (p q : ℝ × ℝ × ℝ) : ℝ :=
  p.1 * q.1 * Y2 + p.2.1 * q.2.1 * U2 + p.2.2 * q.2.2 * N2

/-- the coordinate determinant. -/
def dR (e t w : ℝ × ℝ × ℝ) : ℝ :=
  e.1 * (t.2.1 * w.2.2 - t.2.2 * w.2.1) - e.2.1 * (t.1 * w.2.2 - t.2.2 * w.1) +
    e.2.2 * (t.1 * w.2.1 - t.2.1 * w.1)

theorem cb_inner {y u N : ℝ³} (yu : ⟪y, u⟫ = 0) (yN : ⟪y, N⟫ = 0) (uN : ⟪u, N⟫ = 0)
    (p q : ℝ × ℝ × ℝ) : ⟪cb y u N p, cb y u N q⟫ = ipw ⟪y, y⟫ ⟪u, u⟫ ⟪N, N⟫ p q := by
  have uy : ⟪u, y⟫ = 0 := by rw [real_inner_comm]; exact yu
  have Ny : ⟪N, y⟫ = 0 := by rw [real_inner_comm]; exact yN
  have Nu : ⟪N, u⟫ = 0 := by rw [real_inner_comm]; exact uN
  simp only [cb, ipw, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    yu, yN, uN, uy, Ny, Nu]
  ring

theorem cb_det (y u N : ℝ³) (e t w : ℝ × ℝ × ℝ) :
    Minimality.det3 (cb y u N e) (cb y u N t) (cb y u N w) = dR e t w * Minimality.det3 y u N := by
  simp only [cb, dR, Minimality.det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem cb_sub (y u N : ℝ³) (p q : ℝ × ℝ × ℝ) : cb y u N p - cb y u N q = cb y u N (p - q) := by
  simp only [cb, Prod.fst_sub, Prod.snd_sub, sub_smul]; abel

theorem cb_decomp {y u N : ℝ³} (yu : ⟪y, u⟫ = 0) (yN : ⟪y, N⟫ = 0) (uN : ⟪u, N⟫ = 0)
    (hy : 0 < ⟪y, y⟫) (hu : 0 < ⟪u, u⟫) (hN : 0 < ⟪N, N⟫) (w : ℝ³) :
    w = cb y u N (⟪w, y⟫ / ⟪y, y⟫, ⟪w, u⟫ / ⟪u, u⟫, ⟪w, N⟫ / ⟪N, N⟫) := by
  have hdet := odet yu yN uN hy hu hN
  have uy : ⟪u, y⟫ = 0 := by rw [real_inner_comm]; exact yu
  have Ny : ⟪N, y⟫ = 0 := by rw [real_inner_comm]; exact yN
  have Nu : ⟪N, u⟫ = 0 := by rw [real_inner_comm]; exact uN
  have hW := perp_basis_zero hdet
    (W := w - cb y u N (⟪w, y⟫ / ⟪y, y⟫, ⟪w, u⟫ / ⟪u, u⟫, ⟪w, N⟫ / ⟪N, N⟫)) ?_ ?_ ?_
  · exact (sub_eq_zero.1 hW)
  · simp only [cb, inner_sub_left, inner_add_left, real_inner_smul_left, uy, Ny]
    rw [div_mul_cancel₀ _ hy.ne']; ring
  · simp only [cb, inner_sub_left, inner_add_left, real_inner_smul_left, yu, Nu]
    rw [div_mul_cancel₀ _ hu.ne']; ring
  · simp only [cb, inner_sub_left, inner_add_left, real_inner_smul_left, yN, uN]
    rw [div_mul_cancel₀ _ hN.ne']; ring

theorem lp_scale {a b c m : ℝ} (hm : 0 < m) (h : LexPos3 a b c) : LexPos3 (m * a) (m * b) (m * c) := by
  rcases h with h | ⟨h0, h | ⟨h1, h⟩⟩
  · exact Or.inl (mul_pos hm h)
  · exact Or.inr ⟨by rw [h0, mul_zero], Or.inl (mul_pos hm h)⟩
  · exact Or.inr ⟨by rw [h0, mul_zero], Or.inr ⟨by rw [h1, mul_zero], mul_pos hm h⟩⟩

theorem limD {a b c : ℝ} (H : ∀ h : ℝ, 0 < h → a + h * b < 0) : LexPos3 (-a) (-b) c := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact Or.inl (by linarith)
  · have := H 1 one_pos
    exact Or.inr ⟨by rw [ha, neg_zero], Or.inl (by linarith)⟩
  · exfalso
    rcases le_or_gt 0 b with hb | hb
    · have := H 1 one_pos; linarith
    · have := H (a / (-2 * b)) (div_pos ha (by linarith))
      have hb0 : b ≠ 0 := hb.ne
      have e : a / (-2 * b) * b = -a / 2 := by field_simp
      linarith

theorem limU {a b c : ℝ} (H : ∀ h : ℝ, 0 < h → 0 < a + h * b) : LexPos3 a b c := by
  have := limD (a := -a) (b := -b) (c := c) (fun h hh => by have := H h hh; linarith)
  simpa using this

/-- one split row in frame coordinates. -/
def RowC (Y2 U2 N2 : ℝ) (B D1 D2 : ℝ × ℝ × ℝ) (σ0 : ℝ) (dep E T : ℝ × ℝ × ℝ) : Prop :=
  ∃ s : ℝ, LexPos3 (s * ipw Y2 U2 N2 dep B) (s * ipw Y2 U2 N2 dep D1) (s * ipw Y2 U2 N2 dep D2) ∧
    LexPos3 (σ0 * s * dR E T B) (σ0 * s * dR E T D1) (σ0 * s * dR E T D2)

/-- `Gen.splitAny_of_lex3` in the coordinates of an orthogonal frame. -/
theorem splitC (F : S0xFac 9 s0x_S24 x) {y u N : ℝ³} (yu : ⟪y, u⟫ = 0) (yN : ⟪y, N⟫ = 0)
    (uN : ⟪u, N⟫ = 0) (hω : Minimality.det3 y u N ≠ 0) (P : Fin 7 → ℝ × ℝ × ℝ)
    (hP : ∀ i, x i - x 5 = cb y u N (P i))
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (c : ZMod k → Fin 7) (hc : Function.Injective c)
    (pat : Fin 9 → Bool) (hcyc : S0xCycOK s0x_S24 c pat) (b d1 d2 : ℝ³) (B D1 D2 : ℝ × ℝ × ℝ)
    (hB : b = cb y u N B) (hD1 : d1 = cb y u N D1) (hD2 : d2 = cb y u N D2)
    (hfac : ∀ t : Fin 9,
      LexPos3 (if pat t then ⟪F.N t, b⟫ else -⟪F.N t, b⟫)
              (if pat t then ⟪F.N t, d1⟫ else -⟪F.N t, d1⟫)
              (if pat t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫))
    (a cc : ZMod k) (hca : cc ≠ a) (hca1 : cc ≠ a + 1) (σ0 : ℝ)
    (hrows : ∀ i : ZMod k, i ≠ a → ∀ j : ZMod k, (j = i ∨ j = i + 1) → j ≠ cc →
      RowC ⟪y, y⟫ ⟪u, u⟫ ⟪N, N⟫ B D1 D2 σ0 (P (c j) - P (c cc)) (P (c (i + 1)) - P (c i))
        (P (c (a + 1)) - P (c a))) :
    Gen.SplitAny F := by
  have hd : ∀ i j : Fin 7, x i - x j = cb y u N (P i - P j) := by
    intro i j
    rw [← cb_sub, ← hP i, ← hP j]; abel
  refine Gen.splitAny_of_lex3 F hk c hc pat hcyc b d1 d2 hfac a cc hca hca1
    (σ0 * Minimality.det3 y u N) ?_
  intro i hi j hj hjc
  obtain ⟨s, h1, h2⟩ := hrows i hi j hj hjc
  refine ⟨s, ?_, ?_⟩
  · rw [hd (c j) (c cc), hB, hD1, hD2, cb_inner yu yN uN, cb_inner yu yN uN, cb_inner yu yN uN]
    exact h1
  · rw [hd (c (i + 1)) (c i), hd (c (a + 1)) (c a), hB, hD1, hD2, cb_det, cb_det, cb_det]
    have hω2 : 0 < Minimality.det3 y u N * Minimality.det3 y u N := mul_self_pos.2 hω
    have := lp_scale hω2 h2
    have e : ∀ r : ℝ, σ0 * Minimality.det3 y u N * s * (r * Minimality.det3 y u N) =
        Minimality.det3 y u N * Minimality.det3 y u N * (σ0 * s * r) := fun r => by ring
    rw [e, e, e]; exact this

theorem facOf (F : S0xFac 9 s0x_S24 x) (pat : Fin 9 → Bool) (b d1 d2 : ℝ³)
    (hU : ∀ t, pat t = true → LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d1⟫ ⟪F.N t, d2⟫)
    (hD : ∀ t, pat t = false → LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, d2⟫)) :
    ∀ t : Fin 9,
      LexPos3 (if pat t then ⟪F.N t, b⟫ else -⟪F.N t, b⟫)
              (if pat t then ⟪F.N t, d1⟫ else -⟪F.N t, d1⟫)
              (if pat t then ⟪F.N t, d2⟫ else -⟪F.N t, d2⟫) := by
  intro t
  cases h : pat t
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hD t h
  · simp only [↓reduceIte]; exact hU t h

/-! ## sec. 3: cycles -/

def c35 : ZMod 5 → Fin 7 := ![3, 5, 2, 6, 4]
def pat35 : Fin 9 → Bool := fun t => decide (t = 6 ∨ t = 7 ∨ t = 8)
theorem c35_ok : S0xCycOK s0x_S24 c35 pat35 := by unfold S0xCycOK; decide
theorem c35_inj : Function.Injective c35 := by decide

theorem pat35_up : ∀ t : Fin 9, pat35 t = true → t = 6 ∨ t = 7 ∨ t = 8 := by decide
theorem pat35_dn : ∀ t : Fin 9, pat35 t = false →
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by decide
theorem patA48_up : ∀ t : Fin 9, patA48 t = true → t = 3 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by decide
theorem patA48_dn : ∀ t : Fin 9, patA48 t = false → t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 4 ∨ t = 5 := by
  decide

theorem rows3F : ∀ i j : Fin 5, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 3 →
    (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := by decide
theorem rows3 : ∀ i j : ZMod 5, i ≠ 0 → (j = i ∨ j = i + 1) → j ≠ 3 →
    (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨
      (i = 4 ∧ j = 0) := rows3F
theorem rows4F : ∀ i j : Fin 5, i ≠ 4 → (j = i ∨ j = i + 1) → j ≠ 2 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) := by decide
theorem rows4 : ∀ i j : ZMod 5, i ≠ 4 → (j = i ∨ j = i + 1) → j ≠ 2 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) := rows4F

/-! ## sec. 3: the coordinates on `Orth235` -/

/-- `Orth235` coordinates relative to `x5` in the orthogonal frame `y = x2-x5`, `u = x3-x5`,
`N = x5-x0`: `4 = (0, a2, a3)`, `6 = (g1, g2, g3)` (Astra: `a2 = H`, `a3 = -J0`, `g1 = F`, `g2 = K0`,
`g3 = -L0`). -/
structure OC (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (P : Fin 7 → ℝ × ℝ × ℝ)
    (a2 a3 g1 g2 g3 u3 : ℝ) : Prop where
  yu : ⟪x 2 - x 5, x 3 - x 5⟫ = 0
  yN : ⟪x 2 - x 5, x 5 - x 0⟫ = 0
  uN : ⟪x 3 - x 5, x 5 - x 0⟫ = 0
  hY : 0 < ⟪x 2 - x 5, x 2 - x 5⟫
  hU : 0 < ⟪x 3 - x 5, x 3 - x 5⟫
  hN : 0 < ⟪x 5 - x 0, x 5 - x 0⟫
  hP : ∀ i, x i - x 5 = cb (x 2 - x 5) (x 3 - x 5) (x 5 - x 0) (P i)
  P5 : P 5 = (0, 0, 0)
  P2 : P 2 = (1, 0, 0)
  P3 : P 3 = (0, 1, 0)
  P0 : P 0 = (0, 0, -1)
  P4 : P 4 = (0, a2, a3)
  P6 : P 6 = (g1, g2, g3)
  ha2 : 0 < a2
  ha2g : a2 ≤ g2
  hg2 : g2 < 1
  hg3 : g3 < a3
  ha31 : a3 + 1 ≤ 0
  hg1 : 0 < g1
  hu3 : 0 < u3
  n3 : F.N 3 = u3 • (x 5 - x 2)
  hsw : ∀ h : ℝ, 0 < h → SweepSigns F ((x 3 - x 5) + h • (x 5 - x 0))

theorem pgOfOrth (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hOr : Orth235 x F) : PgCtx x F s t := by
  obtain ⟨hq1, hpd, hd1, -⟩ := A43.orth235_rows F hF hO hOr
  have ht1 := (A43.hdata F hF hO hOr).1
  have hNP : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := by
    rw [show x 3 - x 2 = (x 3 - x 0) - (x 2 - x 0) by abel, inner_sub_right,
      real_inner_comm (x 3 - x 0) (x 5 - x 0), real_inner_comm (x 2 - x 0) (x 5 - x 0),
      hOr.1, hOr.2.1]
    ring
  have hf5 := F.neg 5 0 (by decide)
  have hN5 : ⟪F.N 5, x 5 - x 0⟫ ≤ 0 := by
    rw [n5_N F]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hf5.le
  have hu5 : ⟪F.N 5, x 3 - x 5⟫ < 0 := by
    rw [n5_u F]; exact mul_neg_of_pos_of_neg (by linarith) hf5
  exact ⟨hF, hO, hq1, ht1, hNP, hN5, hu5.le, Or.inl hu5⟩

theorem ocOf (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (hOr : Orth235 x F) : ∃ (P : Fin 7 → ℝ × ℝ × ℝ) (a2 a3 g1 g2 g3 u3 : ℝ),
      OC x F P a2 a3 g1 g2 g3 u3 := by
  have C := pgOfOrth F hF hO hOr
  obtain ⟨yN, uN, yu⟩ := A43.orth_basic F hF hOr
  obtain ⟨hy0, hu0, hN0⟩ := A43.orth_ne F
  have hY : 0 < ⟪x 2 - x 5, x 2 - x 5⟫ := real_inner_self_pos.2 hy0
  have hU : 0 < ⟪x 3 - x 5, x 3 - x 5⟫ := real_inner_self_pos.2 hu0
  have hN : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 hN0
  have uy : ⟪x 3 - x 5, x 2 - x 5⟫ = 0 := by rw [real_inner_comm]; exact yu
  have Ny : ⟪x 5 - x 0, x 2 - x 5⟫ = 0 := by rw [real_inner_comm]; exact yN
  have Nu : ⟪x 5 - x 0, x 3 - x 5⟫ = 0 := by rw [real_inner_comm]; exact uN
  obtain ⟨u3, hu3, hn3⟩ := hOr.2.2.2.2
  have hx3 := h38_hx3 hF
  have hs := h38_hs hF
  have ht1 := (A43.hdata F hF hO hOr).1
  have eA : s • (x 4 - x 5) = (x 3 - x 5) - (s + t - 1) • (x 5 - x 0) := by
    have e1 : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
    rw [e1, hx3, show x 4 - x 0 = (x 4 - x 5) + (x 5 - x 0) by abel]
    module
  have iA : ∀ w : ℝ³, s * ⟪x 4 - x 5, w⟫ = ⟪x 3 - x 5, w⟫ - (s + t - 1) * ⟪x 5 - x 0, w⟫ := by
    intro w
    have := congrArg (fun v => ⟪v, w⟫) eA
    simp only [real_inner_smul_left, inner_sub_left] at this
    simp only [inner_sub_left]
    exact this
  have Ay : ⟪x 4 - x 5, x 2 - x 5⟫ = 0 := by
    have := iA (x 2 - x 5)
    rw [uy, Ny] at this
    have h0 : s * ⟪x 4 - x 5, x 2 - x 5⟫ = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hs.ne'
    · exact h
  have Au : s * ⟪x 4 - x 5, x 3 - x 5⟫ = ⟪x 3 - x 5, x 3 - x 5⟫ := by
    have := iA (x 3 - x 5); rw [Nu] at this; linarith
  have AN : s * ⟪x 4 - x 5, x 5 - x 0⟫ = -(s + t - 1) * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    have := iA (x 5 - x 0); rw [uN] at this; linarith
  refine ⟨fun i => (⟪x i - x 5, x 2 - x 5⟫ / ⟪x 2 - x 5, x 2 - x 5⟫,
      ⟪x i - x 5, x 3 - x 5⟫ / ⟪x 3 - x 5, x 3 - x 5⟫, ⟪x i - x 5, x 5 - x 0⟫ / ⟪x 5 - x 0, x 5 - x 0⟫),
    ⟪x 4 - x 5, x 3 - x 5⟫ / ⟪x 3 - x 5, x 3 - x 5⟫, ⟪x 4 - x 5, x 5 - x 0⟫ / ⟪x 5 - x 0, x 5 - x 0⟫,
    ⟪x 6 - x 5, x 2 - x 5⟫ / ⟪x 2 - x 5, x 2 - x 5⟫, ⟪x 6 - x 5, x 3 - x 5⟫ / ⟪x 3 - x 5, x 3 - x 5⟫,
    ⟪x 6 - x 5, x 5 - x 0⟫ / ⟪x 5 - x 0, x 5 - x 0⟫, u3, ?_⟩
  refine ⟨yu, yN, uN, hY, hU, hN, fun i => cb_decomp yu yN uN hY hU hN (x i - x 5), ?_, ?_, ?_, ?_,
    ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, hu3, hn3, fun h hh => sweepSigns_pge F C hh⟩
  · simp
  · simp only [div_self hY.ne', yu, yN, zero_div]
  · simp only [div_self hU.ne', uy, uN, zero_div]
  · rw [show x 0 - x 5 = -(x 5 - x 0) by abel]
    simp only [inner_neg_left, Ny, Nu, neg_zero, zero_div, neg_div, div_self hN.ne']
  · simp only [Ay, zero_div]
  · have : 0 < ⟪x 4 - x 5, x 3 - x 5⟫ := pos_of_mul_pos_right (by rw [Au]; exact hU) hs.le
    exact div_pos this hU
  · rw [div_le_div_iff_of_pos_right hU]
    have := A43.rim_u F hF hO hOr (le_or_gt _ _)
    rw [show x 4 - x 6 = (x 4 - x 5) - (x 6 - x 5) by abel, inner_sub_left] at this
    linarith
  · rw [div_lt_one hU]
    have := A43.k6_lt F hF hOr
    rw [show x 6 - x 3 = (x 6 - x 5) - (x 3 - x 5) by abel, inner_sub_left] at this
    linarith
  · rw [div_lt_div_iff_of_pos_right hN]
    have := (A43.hdata F hF hO hOr).2.2
    rw [show x 4 - x 6 = (x 4 - x 5) - (x 6 - x 5) by abel, inner_sub_right,
      real_inner_comm (x 4 - x 5) (x 5 - x 0), real_inner_comm (x 6 - x 5) (x 5 - x 0)] at this
    linarith
  · have h1 : ⟪x 4 - x 5, x 5 - x 0⟫ + ⟪x 5 - x 0, x 5 - x 0⟫ ≤ 0 := by
      have : s * (⟪x 4 - x 5, x 5 - x 0⟫ + ⟪x 5 - x 0, x 5 - x 0⟫) ≤ 0 := by
        rw [mul_add, AN]; nlinarith
      by_contra hc; push Not at hc
      nlinarith [mul_pos hs hc]
    have : ⟪x 4 - x 5, x 5 - x 0⟫ / ⟪x 5 - x 0, x 5 - x 0⟫ + 1 =
        (⟪x 4 - x 5, x 5 - x 0⟫ + ⟪x 5 - x 0, x 5 - x 0⟫) / ⟪x 5 - x 0, x 5 - x 0⟫ := by
      field_simp
    rw [this]; exact div_nonpos_of_nonpos_of_nonneg h1 hN.le
  · have h3 : ⟪F.N 3, x 6 - x 5⟫ < 0 := A52.fn F 3 6 5 (by decide) (by decide)
    rw [hn3, real_inner_smul_left,
      show x 5 - x 2 = -(x 2 - x 5) by abel, inner_neg_left, real_inner_comm] at h3
    have : 0 < ⟪x 6 - x 5, x 2 - x 5⟫ := by nlinarith
    exact div_pos this hY

/-! ## sec. 3: the views -/

macro "lexl" : tactic => `(tactic| first
  | exact lp1 (by linarith)
  | exact lp2 (by linarith) (by linarith)
  | exact lp3 (by linarith) (by linarith) (by linarith))

macro "rowt" : tactic => `(tactic| first
  | (refine ⟨1, ?_, ?_⟩ <;> simp only [ipw, dR, Prod.mk_sub_mk] <;> lexl)
  | (refine ⟨-1, ?_, ?_⟩ <;> simp only [ipw, dR, Prod.mk_sub_mk] <;> lexl))

section views
variable {F : S0xFac 9 s0x_S24 x} {P : Fin 7 → ℝ × ℝ × ℝ} {a2 a3 g1 g2 g3 u3 : ℝ}

theorem OC.hω (O : OC x F P a2 a3 g1 g2 g3 u3) :
    Minimality.det3 (x 2 - x 5) (x 3 - x 5) (x 5 - x 0) ≠ 0 :=
  odet O.yu O.yN O.uN O.hY O.hU O.hN

theorem OC.ev2 (O : OC x F P a2 a3 g1 g2 g3 u3) (i j k l : Fin 7) :
    ⟪x i - x j, x k - x l⟫ = ipw ⟪x 2 - x 5, x 2 - x 5⟫ ⟪x 3 - x 5, x 3 - x 5⟫ ⟪x 5 - x 0, x 5 - x 0⟫
      (P i - P j) (P k - P l) := by
  have hd : ∀ i j : Fin 7, x i - x j = cb (x 2 - x 5) (x 3 - x 5) (x 5 - x 0) (P i - P j) := by
    intro i j
    rw [← cb_sub, ← O.hP i, ← O.hP j]; abel
  rw [hd i j, hd k l, cb_inner O.yu O.yN O.uN]

theorem OC.evc (O : OC x F P a2 a3 g1 g2 g3 u3) (i j : Fin 7) (q : ℝ × ℝ × ℝ) :
    ⟪x i - x j, cb (x 2 - x 5) (x 3 - x 5) (x 5 - x 0) q⟫ =
      ipw ⟪x 2 - x 5, x 2 - x 5⟫ ⟪x 3 - x 5, x 3 - x 5⟫ ⟪x 5 - x 0, x 5 - x 0⟫ (P i - P j) q := by
  have hd : x i - x j = cb (x 2 - x 5) (x 3 - x 5) (x 5 - x 0) (P i - P j) := by
    rw [← cb_sub, ← O.hP i, ← O.hP j]; abel
  rw [hd, cb_inner O.yu O.yN O.uN]

theorem OC.n3v (O : OC x F P a2 a3 g1 g2 g3 u3) (w : ℝ³) :
    ⟪F.N 3, w⟫ = -(u3 * ⟪x 2 - x 5, w⟫) := by
  rw [O.n3, real_inner_smul_left, show x 5 - x 2 = -(x 2 - x 5) by abel, inner_neg_left]; ring

theorem swi (V : ℝ³) (h : ℝ) (u N : ℝ³) : ⟪V, u + h • N⟫ = ⟪V, u⟫ + h * ⟪V, N⟫ := by
  rw [inner_add_right, real_inner_smul_right]

theorem cbu : x 3 - x 5 = cb (x 2 - x 5) (x 3 - x 5) (x 5 - x 0) (0, 1, 0) := by simp [cb]
theorem cbN : x 5 - x 0 = cb (x 2 - x 5) (x 3 - x 5) (x 5 - x 0) (0, 0, 1) := by simp [cb]
theorem cbmN : x 0 - x 5 = cb (x 2 - x 5) (x 3 - x 5) (x 5 - x 0) (0, 0, -1) := by
  simp only [cb, zero_smul, zero_add, neg_smul, one_smul]; abel
theorem cby : x 2 - x 5 = cb (x 2 - x 5) (x 3 - x 5) (x 5 - x 0) (1, 0, 0) := by simp [cb]
theorem cbmy : x 5 - x 2 = cb (x 2 - x 5) (x 3 - x 5) (x 5 - x 0) (-1, 0, 0) := by
  simp only [cb, zero_smul, add_zero, neg_smul, one_smul]; abel
theorem cbZ (h0 : ℝ) : (x 3 - x 5) + h0 • (x 5 - x 0) = cb (x 2 - x 5) (x 3 - x 5) (x 5 - x 0) (0, 1, h0) := by
  simp [cb]

/-- facet signs along the lex direction `(u, N, ·)` (limits of the sweep). -/
theorem OC.swD (O : OC x F P a2 a3 g1 g2 g3 u3) (t : Fin 9)
    (ht : ∀ h : ℝ, 0 < h → SweepSigns F ((x 3 - x 5) + h • (x 5 - x 0)) →
      ⟪F.N t, (x 3 - x 5) + h • (x 5 - x 0)⟫ < 0) (c : ℝ) :
    LexPos3 (-⟪F.N t, x 3 - x 5⟫) (-⟪F.N t, x 5 - x 0⟫) c :=
  limD (fun h hh => by have := ht h hh (O.hsw h hh); rwa [swi] at this)

theorem OC.swU (O : OC x F P a2 a3 g1 g2 g3 u3) (t : Fin 9)
    (ht : ∀ h : ℝ, 0 < h → SweepSigns F ((x 3 - x 5) + h • (x 5 - x 0)) →
      0 < ⟪F.N t, (x 3 - x 5) + h • (x 5 - x 0)⟫) (c : ℝ) :
    LexPos3 ⟪F.N t, x 3 - x 5⟫ ⟪F.N t, x 5 - x 0⟫ c :=
  limU (fun h hh => by have := ht h hh (O.hsw h hh); rwa [swi] at this)

/-- **3a** (`F < 1`): lex view `(u, N, y)`, rim `3 5 2 6 4`, base `35`, split at 2. -/
theorem OC.splitV1 (O : OC x F P a2 a3 g1 g2 g3 u3) (hF1 : g1 < 1) : Gen.SplitAny F := by
  have hn8 : 0 < ⟪F.N 8, x 3 - x 5⟫ := A52.fp F 8 3 5 (by decide) (by decide)
  have yN := O.yN; have yu := O.yu; have hY := O.hY; have hU := O.hU; have hN := O.hN
  have hu3 := O.hu3; have hg1 := O.hg1; have ha2 := O.ha2; have ha31 := O.ha31
  have p1 : 0 < g2 * ⟪x 3 - x 5, x 3 - x 5⟫ := mul_pos (by linarith [O.ha2g]) hU
  have p2 : 0 < a2 * ⟪x 3 - x 5, x 3 - x 5⟫ := mul_pos ha2 hU
  have p3 : 0 < u3 * ⟪x 2 - x 5, x 2 - x 5⟫ := mul_pos hu3 hY
  refine splitC F O.yu O.yN O.uN O.hω P O.hP (by norm_num) c35 c35_inj pat35 c35_ok
    (x 3 - x 5) (x 5 - x 0) (x 2 - x 5) (0, 1, 0) (0, 0, 1) (1, 0, 0) cbu cbN cby ?_ 0 2
    (by decide) (by decide) 1 ?_
  · refine facOf F pat35 _ _ _ ?_ ?_
    · intro t ht
      rcases pat35_up t ht with rfl | rfl | rfl
      · exact O.swU 6 (fun h _ hS => hS.2.2.2.2.2.2.1) _
      · exact O.swU 7 (fun h _ hS => hS.2.2.2.2.2.2.2) _
      · exact lp1 hn8
    · intro t ht
      rcases pat35_dn t ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact O.swD 0 (fun h _ hS => hS.1) _
      · exact O.swD 1 (fun h _ hS => hS.2.1) _
      · exact O.swD 2 (fun h _ hS => hS.2.2.1) _
      · refine lp3 ?_ ?_ ?_ <;> rw [O.n3v]
        · rw [yu]; ring
        · rw [yN]; ring
        · linarith
      · exact O.swD 4 (fun h _ hS => hS.2.2.2.1) _
      · exact O.swD 5 (fun h _ hS => hS.2.2.2.2.1) _
  · intro i hi j hj hjc
    rcases A52.rows_c i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show RowC _ _ _ _ _ _ _ (P 5 - P 2) (P 2 - P 5) (P 5 - P 3)
      simp only [O.P2, O.P3, O.P5]; rowt
    · show RowC _ _ _ _ _ _ _ (P 6 - P 2) (P 6 - P 2) (P 5 - P 3)
      simp only [O.P2, O.P3, O.P5, O.P6]; rowt
    · show RowC _ _ _ _ _ _ _ (P 6 - P 2) (P 4 - P 6) (P 5 - P 3)
      simp only [O.P2, O.P3, O.P5, O.P6, O.P4]; rowt
    · show RowC _ _ _ _ _ _ _ (P 4 - P 2) (P 4 - P 6) (P 5 - P 3)
      simp only [O.P2, O.P3, O.P5, O.P6, O.P4]; rowt
    · show RowC _ _ _ _ _ _ _ (P 4 - P 2) (P 3 - P 4) (P 5 - P 3)
      simp only [O.P2, O.P3, O.P5, O.P4]; rowt
    · show RowC _ _ _ _ _ _ _ (P 3 - P 2) (P 3 - P 4) (P 5 - P 3)
      simp only [O.P2, O.P3, O.P5, O.P4]; rowt

/-- **3b** (`F > 1`, `H < K0`): lex view `(u, N, -y)`, rim `0 4 6 2 5`, base `62`, split at 4. -/
theorem OC.splitV2 (O : OC x F P a2 a3 g1 g2 g3 u3) (hF1 : 1 < g1) (hK : a2 < g2) :
    Gen.SplitAny F := by
  have hn8 : 0 < ⟪F.N 8, x 3 - x 5⟫ := A52.fp F 8 3 5 (by decide) (by decide)
  have yN := O.yN; have yu := O.yu; have hY := O.hY; have hU := O.hU; have hN := O.hN
  have hu3 := O.hu3; have hg1 := O.hg1; have ha2 := O.ha2; have ha31 := O.ha31; have hg3 := O.hg3
  have p1 : 0 < (g2 - a2) * ⟪x 3 - x 5, x 3 - x 5⟫ := mul_pos (by linarith) hU
  have p2 : 0 < a2 * ⟪x 3 - x 5, x 3 - x 5⟫ := mul_pos ha2 hU
  have p3 : 0 < u3 * ⟪x 2 - x 5, x 2 - x 5⟫ := mul_pos hu3 hY
  have p4 : g1 * a3 < 0 := mul_neg_of_pos_of_neg hg1 (by linarith)
  refine splitC F O.yu O.yN O.uN O.hω P O.hP (by norm_num) cycA48 cycA48_inj patA48 cycA48_ok
    (x 3 - x 5) (x 5 - x 0) (x 5 - x 2) (0, 1, 0) (0, 0, 1) (-1, 0, 0) cbu cbN cbmy ?_ 2 1
    (by decide) (by decide) (-1) ?_
  · refine facOf F patA48 _ _ _ ?_ ?_
    · intro t ht
      rcases patA48_up t ht with rfl | rfl | rfl | rfl
      · refine lp3 ?_ ?_ ?_ <;> rw [O.n3v]
        · rw [yu]; ring
        · rw [yN]; ring
        · rw [show x 5 - x 2 = -(x 2 - x 5) by abel, inner_neg_right]; linarith
      · exact O.swU 6 (fun h _ hS => hS.2.2.2.2.2.2.1) _
      · exact O.swU 7 (fun h _ hS => hS.2.2.2.2.2.2.2) _
      · exact lp1 hn8
    · intro t ht
      rcases patA48_dn t ht with rfl | rfl | rfl | rfl | rfl
      · exact O.swD 0 (fun h _ hS => hS.1) _
      · exact O.swD 1 (fun h _ hS => hS.2.1) _
      · exact O.swD 2 (fun h _ hS => hS.2.2.1) _
      · exact O.swD 4 (fun h _ hS => hS.2.2.2.1) _
      · exact O.swD 5 (fun h _ hS => hS.2.2.2.2.1) _
  · intro i hi j hj hjc
    rcases rows_cases i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show RowC _ _ _ _ _ _ _ (P 0 - P 4) (P 4 - P 0) (P 2 - P 6)
      simp only [O.P0, O.P2, O.P4, O.P6]
      refine ⟨-1, ?_, ?_⟩ <;> simp only [ipw, dR, Prod.mk_sub_mk]
      · exact lp1 (by linarith)
      · rcases ha31.lt_or_eq with h | h
        · have := mul_pos_of_neg_of_neg h (show 1 - g1 < 0 by linarith)
          exact lp1 (by linarith)
        · have := mul_pos ha2 (show 0 < g1 - 1 by linarith)
          exact lp2 (by rw [show a3 = -1 by linarith]; ring) (by linarith)
    · show RowC _ _ _ _ _ _ _ (P 6 - P 4) (P 6 - P 4) (P 2 - P 6)
      simp only [O.P2, O.P4, O.P6]; rowt
    · show RowC _ _ _ _ _ _ _ (P 2 - P 4) (P 5 - P 2) (P 2 - P 6)
      simp only [O.P2, O.P4, O.P5, O.P6]; rowt
    · show RowC _ _ _ _ _ _ _ (P 5 - P 4) (P 5 - P 2) (P 2 - P 6)
      simp only [O.P2, O.P4, O.P5, O.P6]; rowt
    · show RowC _ _ _ _ _ _ _ (P 5 - P 4) (P 0 - P 5) (P 2 - P 6)
      simp only [O.P0, O.P2, O.P4, O.P5, O.P6]; rowt
    · show RowC _ _ _ _ _ _ _ (P 0 - P 4) (P 0 - P 5) (P 2 - P 6)
      simp only [O.P0, O.P2, O.P4, O.P5, O.P6]; rowt

/-- **3c**, `z4(h0) > 0` (`F >= 1`, facet 8 not down at `Z0 = u + h0 N`, `z6(h0) = 0`): lex view
`(Z0, -N, y)`, rim `3 5 2 6 4`, base `35`, split at 6. -/
theorem OC.splitV3 (O : OC x F P a2 a3 g1 g2 g3 u3) (hF1 : 1 ≤ g1) {h0 : ℝ} (hh0 : 0 < h0)
    (hz6 : g2 * ⟪x 3 - x 5, x 3 - x 5⟫ + g3 * h0 * ⟪x 5 - x 0, x 5 - x 0⟫ = 0)
    (hz4 : 0 < a2 * ⟪x 3 - x 5, x 3 - x 5⟫ + a3 * h0 * ⟪x 5 - x 0, x 5 - x 0⟫)
    (h8 : 0 ≤ ⟪F.N 8, (x 3 - x 5) + h0 • (x 5 - x 0)⟫) : Gen.SplitAny F := by
  have hn8 : 0 < ⟪F.N 8, x 3 - x 5⟫ := A52.fp F 8 3 5 (by decide) (by decide)
  have yN := O.yN; have yu := O.yu; have hY := O.hY; have hU := O.hU; have hN := O.hN
  have hu3 := O.hu3; have hg1 := O.hg1; have ha2 := O.ha2; have ha31 := O.ha31; have hg3 := O.hg3
  have p3 : 0 < u3 * ⟪x 2 - x 5, x 2 - x 5⟫ := mul_pos hu3 hY
  have p5 : g3 * ⟪x 5 - x 0, x 5 - x 0⟫ < 0 := mul_neg_of_neg_of_pos (by linarith) hN
  have p6 : 0 < g1 * h0 := mul_pos hg1 hh0
  have hS := O.hsw h0 hh0
  obtain ⟨s0, s1, s2, s4, s5, s3, s6, s7⟩ := hS
  refine splitC F O.yu O.yN O.uN O.hω P O.hP (by norm_num) c35 c35_inj pat35 c35_ok
    ((x 3 - x 5) + h0 • (x 5 - x 0)) (x 0 - x 5) (x 2 - x 5) (0, 1, h0) (0, 0, -1) (1, 0, 0)
    (cbZ h0) cbmN cby ?_ 0 3 (by decide) (by decide) 1 ?_
  · refine facOf F pat35 _ _ _ ?_ ?_
    · intro t ht
      rcases pat35_up t ht with rfl | rfl | rfl
      · exact lp1 s6
      · exact lp1 s7
      · rcases h8.lt_or_eq with h | h
        · exact lp1 h
        · refine lp2 h.symm ?_
          rw [swi] at h
          rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_right]
          have : h0 * ⟪F.N 8, x 5 - x 0⟫ < 0 := by linarith
          have := neg_of_mul_neg_right this hh0.le
          linarith
    · intro t ht
      rcases pat35_dn t ht with rfl | rfl | rfl | rfl | rfl | rfl
      · exact lp1 (by linarith)
      · exact lp1 (by linarith)
      · exact lp1 (by linarith)
      · refine lp3 ?_ ?_ ?_ <;> rw [O.n3v]
        · rw [swi, yu, yN]; ring
        · rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_right, yN]; ring
        · linarith
      · exact lp1 (by linarith)
      · exact lp1 (by linarith)
  · intro i hi j hj hjc
    rcases rows3 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show RowC _ _ _ _ _ _ _ (P 5 - P 6) (P 2 - P 5) (P 5 - P 3)
      simp only [O.P2, O.P3, O.P5, O.P6]; rowt
    · show RowC _ _ _ _ _ _ _ (P 2 - P 6) (P 2 - P 5) (P 5 - P 3)
      simp only [O.P2, O.P3, O.P5, O.P6]; rowt
    · show RowC _ _ _ _ _ _ _ (P 2 - P 6) (P 6 - P 2) (P 5 - P 3)
      simp only [O.P2, O.P3, O.P5, O.P6]
      refine ⟨-1, ?_, ?_⟩ <;> simp only [ipw, dR, Prod.mk_sub_mk]
      · exact lp2 (by linarith) (by linarith)
      · rcases hF1.lt_or_eq with h | h
        · have := mul_pos (show 0 < g1 - 1 by linarith) hh0
          exact lp1 (by linarith)
        · exact lp3 (by rw [← h]; ring) (by rw [← h]; ring) (by linarith)
    · show RowC _ _ _ _ _ _ _ (P 4 - P 6) (P 4 - P 6) (P 5 - P 3)
      simp only [O.P3, O.P4, O.P5, O.P6]; rowt
    · show RowC _ _ _ _ _ _ _ (P 4 - P 6) (P 3 - P 4) (P 5 - P 3)
      simp only [O.P3, O.P4, O.P5, O.P6]; rowt
    · show RowC _ _ _ _ _ _ _ (P 3 - P 6) (P 3 - P 4) (P 5 - P 3)
      simp only [O.P3, O.P4, O.P5, O.P6]; rowt

/-- **3c**, `z4(h0) < 0` (`F = 1`, facet 8 up at `Z0`): lex view `(Z0, N, -y)`, rim `0 4 6 2 5`,
base `50`, split at 6. -/
theorem OC.splitV4 (O : OC x F P a2 a3 g1 g2 g3 u3) (hF1 : g1 = 1) {h0 : ℝ} (hh0 : 0 < h0)
    (hz6 : g2 * ⟪x 3 - x 5, x 3 - x 5⟫ + g3 * h0 * ⟪x 5 - x 0, x 5 - x 0⟫ = 0)
    (hz4 : a2 * ⟪x 3 - x 5, x 3 - x 5⟫ + a3 * h0 * ⟪x 5 - x 0, x 5 - x 0⟫ < 0)
    (h8 : 0 < ⟪F.N 8, (x 3 - x 5) + h0 • (x 5 - x 0)⟫) : Gen.SplitAny F := by
  have yN := O.yN; have yu := O.yu; have hY := O.hY; have hU := O.hU; have hN := O.hN
  have hu3 := O.hu3; have hg1 := O.hg1; have ha2 := O.ha2; have ha31 := O.ha31; have hg3 := O.hg3
  have hg2 : 0 < g2 := by linarith [O.ha2g]
  have p3 : 0 < u3 * ⟪x 2 - x 5, x 2 - x 5⟫ := mul_pos hu3 hY
  have p5 : g3 * ⟪x 5 - x 0, x 5 - x 0⟫ < 0 := mul_neg_of_neg_of_pos (by linarith) hN
  have p7 : 0 < h0 * ⟪x 5 - x 0, x 5 - x 0⟫ := mul_pos hh0 hN
  have hS := O.hsw h0 hh0
  obtain ⟨s0, s1, s2, s4, s5, s3, s6, s7⟩ := hS
  refine splitC F O.yu O.yN O.uN O.hω P O.hP (by norm_num) cycA48 cycA48_inj patA48 cycA48_ok
    ((x 3 - x 5) + h0 • (x 5 - x 0)) (x 5 - x 0) (x 5 - x 2) (0, 1, h0) (0, 0, 1) (-1, 0, 0)
    (cbZ h0) cbN cbmy ?_ 4 2 (by decide) (by decide) (-1) ?_
  · refine facOf F patA48 _ _ _ ?_ ?_
    · intro t ht
      rcases patA48_up t ht with rfl | rfl | rfl | rfl
      · refine lp3 ?_ ?_ ?_ <;> rw [O.n3v]
        · rw [swi, yu, yN]; ring
        · rw [yN]; ring
        · rw [show x 5 - x 2 = -(x 2 - x 5) by abel, inner_neg_right]; linarith
      · exact lp1 s6
      · exact lp1 s7
      · exact lp1 h8
    · intro t ht
      rcases patA48_dn t ht with rfl | rfl | rfl | rfl | rfl
      · exact lp1 (by linarith)
      · exact lp1 (by linarith)
      · exact lp1 (by linarith)
      · exact lp1 (by linarith)
      · exact lp1 (by linarith)
  · intro i hi j hj hjc
    rcases rows4 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show RowC _ _ _ _ _ _ _ (P 0 - P 6) (P 4 - P 0) (P 0 - P 5)
      simp only [O.P0, O.P4, O.P5, O.P6]; rowt
    · show RowC _ _ _ _ _ _ _ (P 4 - P 6) (P 4 - P 0) (P 0 - P 5)
      simp only [O.P0, O.P4, O.P5, O.P6]; rowt
    · show RowC _ _ _ _ _ _ _ (P 4 - P 6) (P 6 - P 4) (P 0 - P 5)
      simp only [O.P0, O.P4, O.P5, O.P6]; rowt
    · show RowC _ _ _ _ _ _ _ (P 2 - P 6) (P 2 - P 6) (P 0 - P 5)
      simp only [O.P0, O.P2, O.P5, O.P6]; rowt
    · show RowC _ _ _ _ _ _ _ (P 2 - P 6) (P 5 - P 2) (P 0 - P 5)
      simp only [O.P0, O.P2, O.P5, O.P6]; rowt
    · show RowC _ _ _ _ _ _ _ (P 5 - P 6) (P 5 - P 2) (P 0 - P 5)
      simp only [O.P0, O.P2, O.P5, O.P6]; rowt

/-- **sec. 3** on the frame: a split, or the parallel edge (`LexAny` excluded). -/
theorem OC.main (O : OC x F P a2 a3 g1 g2 g3 u3) (hL : ¬ Gen.LexAny F) :
    Gen.SplitAny F ∨ A48.ParEdge x := by
  have yN := O.yN; have yu := O.yu; have hY := O.hY; have hU := O.hU; have hN := O.hN
  have hu3 := O.hu3; have hg1 := O.hg1; have ha2 := O.ha2; have ha31 := O.ha31; have hg3 := O.hg3
  have hg2 : 0 < g2 := by linarith [O.ha2g]
  have hg3n : g3 < 0 := by linarith
  have p5 : g3 * ⟪x 5 - x 0, x 5 - x 0⟫ < 0 := mul_neg_of_neg_of_pos hg3n hN
  have hn8 : 0 < ⟪F.N 8, x 3 - x 5⟫ := A52.fp F 8 3 5 (by decide) (by decide)
  rcases lt_or_ge g1 1 with hF1 | hF1
  · exact Or.inl (O.splitV1 hF1)
  obtain ⟨h0, hh0d⟩ : ∃ h0 : ℝ,
      h0 = -(g2 * ⟪x 3 - x 5, x 3 - x 5⟫) / (g3 * ⟪x 5 - x 0, x 5 - x 0⟫) := ⟨_, rfl⟩
  have hh0 : 0 < h0 := by
    rw [hh0d]; exact div_pos_of_neg_of_neg (by linarith [mul_pos hg2 hU]) p5
  have hz6 : g2 * ⟪x 3 - x 5, x 3 - x 5⟫ + g3 * h0 * ⟪x 5 - x 0, x 5 - x 0⟫ = 0 := by
    have hg30 : g3 ≠ 0 := hg3n.ne
    have hN0 : ⟪x 5 - x 0, x 5 - x 0⟫ ≠ 0 := hN.ne'
    rw [hh0d]; field_simp; ring
  have p7 : 0 < h0 * ⟪x 5 - x 0, x 5 - x 0⟫ := mul_pos hh0 hN
  have hS := O.hsw h0 hh0
  -- inner products at `Z0 = u + h0 N`
  have eZ : ∀ i j : Fin 7, ⟪x i - x j, (x 3 - x 5) + h0 • (x 5 - x 0)⟫ =
      ipw ⟪x 2 - x 5, x 2 - x 5⟫ ⟪x 3 - x 5, x 3 - x 5⟫ ⟪x 5 - x 0, x 5 - x 0⟫ (P i - P j) (0, 1, h0) :=
    fun i j => by rw [cbZ, O.evc]
  have yZ : ⟪x 2 - x 5, (x 3 - x 5) + h0 • (x 5 - x 0)⟫ = 0 := by rw [swi, yu, yN]; ring
  have uZ : 0 < ⟪x 3 - x 5, (x 3 - x 5) + h0 • (x 5 - x 0)⟫ := by
    rw [eZ]; simp only [O.P3, O.P5, ipw, Prod.mk_sub_mk]; linarith
  have JZ : ⟪x 6 - x 2, (x 3 - x 5) + h0 • (x 5 - x 0)⟫ = 0 := by
    rw [eZ]; simp only [O.P2, O.P6, ipw, Prod.mk_sub_mk]; linarith
  have n3Z : ⟪F.N 3, (x 3 - x 5) + h0 • (x 5 - x 0)⟫ = 0 := by rw [O.n3v, yZ]; ring
  have n8e : ⟪F.N 8, (x 3 - x 5) + h0 • (x 5 - x 0)⟫ =
      ⟪F.N 8, x 3 - x 5⟫ + h0 * ⟪F.N 8, x 5 - x 0⟫ := swi _ _ _ _
  rcases lt_or_ge ⟪F.N 8, (x 3 - x 5) + h0 • (x 5 - x 0)⟫ 0 with h8 | h8
  · -- facet 8 down at `Z0`: the rim `5 2 6 3` closes
    exfalso
    refine closer5263 F hL (d1 := x 0 - x 5) (d2 := x 2 - x 5) hS ?_ (lp1 (by linarith)) ?_ ?_ ?_ uZ
    · refine lp3 ?_ ?_ ?_ <;> rw [O.n3v]
      · rw [yZ]; ring
      · rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_right, yN]; ring
      · nlinarith [mul_pos hu3 hY]
    · refine lp3 yZ ?_ hY
      rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_right, yN, neg_zero]
    · refine lp2 JZ ?_
      rw [O.ev2 6 2 0 5]; simp only [O.P0, O.P2, O.P5, O.P6, ipw, Prod.mk_sub_mk]; linarith
    · rw [eZ]; simp only [O.P3, O.P6, ipw, Prod.mk_sub_mk]; linarith
  rcases lt_or_ge 0 (a2 * ⟪x 3 - x 5, x 3 - x 5⟫ + a3 * h0 * ⟪x 5 - x 0, x 5 - x 0⟫) with hz4 | hz4
  · exact Or.inl (O.splitV3 hF1 hh0 hz6 hz4 h8)
  rcases hF1.lt_or_eq with hF1' | hF1'
  · have hK : a2 < g2 := by
      have q1 : 0 < (a3 - g3) * (h0 * ⟪x 5 - x 0, x 5 - x 0⟫) := mul_pos (by linarith) p7
      have q2 : (a2 - g2) * ⟪x 3 - x 5, x 3 - x 5⟫ < 0 := by linarith
      have := neg_of_mul_neg_left q2 hU.le
      linarith
    exact Or.inl (O.splitV2 hF1' hK)
  rcases h8.lt_or_eq with h8p | h80
  · rcases hz4.lt_or_eq with hz4n | hz40
    · exact Or.inl (O.splitV4 hF1'.symm hh0 hz6 hz4n h8p)
    · -- the parallel edge
      right
      have key : (a3 * g2 - a2 * g3) * ⟪x 3 - x 5, x 3 - x 5⟫ = 0 := by
        linear_combination a3 * hz6 - g3 * hz40
      have hag : a3 * g2 = a2 * g3 := by
        rcases mul_eq_zero.1 key with h | h
        · linarith
        · exact absurd h hU.ne'
      have e4 : x 4 - x 5 = a2 • (x 3 - x 5) + a3 • (x 5 - x 0) := by
        have := O.hP 4; rw [O.P4] at this; simpa [cb] using this
      have e6 : x 6 - x 5 = g1 • (x 2 - x 5) + g2 • (x 3 - x 5) + g3 • (x 5 - x 0) := by
        have := O.hP 6; rw [O.P6] at this; simpa [cb] using this
      refine ⟨a2 / g2, div_pos ha2 hg2, ?_⟩
      have ea2 : a2 = a2 / g2 * g2 := by field_simp
      have ea3 : a3 = a2 / g2 * g3 := by field_simp; linarith
      rw [e4, show x 6 - x 2 = (x 6 - x 5) - (x 2 - x 5) by abel, e6, ← hF1']
      conv_lhs => rw [ea2, ea3]
      module
  · -- facet 8 tangent at `Z0`: the sec. 2 view (`n3(T) = 0`)
    exfalso
    have h8N : ⟪F.N 8, x 5 - x 0⟫ < 0 := by
      have : h0 * ⟪F.N 8, x 5 - x 0⟫ < 0 := by linarith
      exact neg_of_mul_neg_right this hh0.le
    refine n8core F hL hS uZ ?_ n3Z yZ ?_ ?_ h80.symm h8N (by rw [yN]) ?_ (Or.inr ⟨?_, ?_⟩)
    · rw [eZ]; simp only [O.P0, O.P5, ipw, Prod.mk_sub_mk]; linarith
    · rw [eZ]; simp only [O.P2, O.P6, ipw, Prod.mk_sub_mk]; linarith
    · rw [eZ]; simp only [O.P4, O.P6, ipw, Prod.mk_sub_mk]; linarith
    · rw [O.ev2 6 5 5 0]; simp only [O.P0, O.P5, O.P6, ipw, Prod.mk_sub_mk]; linarith
    · rw [O.n3v, O.ev2 2 5 2 6]; simp only [O.P2, O.P5, O.P6, ipw, Prod.mk_sub_mk, ← hF1']
      linarith
    · rw [O.ev2 4 6 5 0]; simp only [O.P0, O.P4, O.P5, O.P6, ipw, Prod.mk_sub_mk]
      nlinarith [mul_pos (show 0 < a3 - g3 by linarith) hN]

end views

/-- **A48 sec. 3**: `OrthSplitParW` holds. -/
theorem orthSplitParW : A48b.OrthSplitParW := by
  intro x F s t hF hO hOr
  obtain ⟨P, a2, a3, g1, g2, g3, u3, O⟩ := ocOf F hF hO hOr
  exact O.main (h38_hnl hF)

theorem orthSplitPar : A48.OrthSplitPar := A48b.orthSplitPar_of_W orthSplitParW

/-- **Astra A48 sec. 2, `N8ZeroSplit`**: unconditional (the foot argument gives `D.T > 0`). -/
theorem n8ZeroSplit : A48.N8ZeroSplit := by
  intro x F s t C hpos hZ
  exact (n8zero_close F C hpos hZ (Or.inl (n8zero_dt F C hpos hZ))).elim

/-- root v80 form of leaf (c1), unconditional. -/
theorem c1_root :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), H38Res4 x F s t → Yf x 5 0 ≤ Yf x 3 0 →
      (Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x) → False :=
  A48b.c1_root n8ZeroSplit orthSplitParW A52.parRes

/-- root v80 form of leaf (f), unconditional. -/
theorem f_root :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      (A41f2.FCtx x F s t ∧ (Orth235 x F ∨ Copl2456 x ∨ Perp34_256 x)) → False :=
  A48b.f_root n8ZeroSplit orthSplitParW A52.parRes

end Minimality.A48c
