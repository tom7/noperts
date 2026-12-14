module

public import Minimality.G13Corner5

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13Corner6: formalization of Carbon A387 (hand): the `<x2-x6, W> = 0` tie of `RN7m13_5`, the circle-236
view at `z2 = z6` (`t26`) on `RN7m13` half B and `RH4Rem`, and the corner `B1LCorner6`.
-/

namespace Minimality.G13Corner6Proof

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.T24.Z0 Minimality.T24.ChamberAssembly
  Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain Minimality.MuReciprocal
  Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2
  Minimality.ChainTails3 Minimality.ChainTails4 Minimality.ChainTails6 Minimality.ChainTails13
  Minimality.ViewA Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.W7Circle
  Minimality.G13Generic Minimality.G13Kill Minimality.G13Assembly2 Minimality.G13Tie Minimality.G13Q
  Minimality.RimCell Minimality.Circle012Lex Minimality.RimBridge24 Minimality.RimBridge Minimality.ViewP
  Minimality.EdgeOrient24 Minimality.G13TieProof Minimality.G13TieCProof Minimality.G13NoAlt
  Minimality.G13CornerProof Minimality.HeadAltitude Minimality.T24.ResidueRows Minimality.G13FinalProof
  Minimality.BoxV012Proof Minimality.G13Corner3Proof Minimality.G13Corner4Proof Minimality.W7Mid
  Minimality.Gen Minimality.G13Corner5Proof

variable {x : Fin 7 → ℝ³}

/-! ### 1. Linear algebra: a view with prescribed signs -/

macro "crd" : tactic => `(tactic| simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
  conj_trivial, Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
  Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk])

/-- Expansion in the basis `a, b, a x b` with the dual vectors. -/
theorem expand_dual (a b y : ℝ³) :
    (⟪Minimality.cross a b, Minimality.cross a b⟫) • y =
      ⟪y, Minimality.cross b (Minimality.cross a b)⟫ • a +
      ⟪y, Minimality.cross (Minimality.cross a b) a⟫ • b +
      ⟪y, Minimality.cross a b⟫ • Minimality.cross a b := by
  ext i
  fin_cases i <;>
  simp only [PiLp.inner_apply, Fin.sum_univ_three, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial, Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> ring

theorem du_aa (a b : ℝ³) :
    ⟪a, Minimality.cross b (Minimality.cross a b)⟫ = ⟪Minimality.cross a b, Minimality.cross a b⟫ := by
  crd; ring

theorem du_ba (a b : ℝ³) : ⟪b, Minimality.cross b (Minimality.cross a b)⟫ = 0 := by crd; ring

theorem du_ab (a b : ℝ³) : ⟪a, Minimality.cross (Minimality.cross a b) a⟫ = 0 := by crd; ring

theorem du_bb (a b : ℝ³) :
    ⟪b, Minimality.cross (Minimality.cross a b) a⟫ = ⟪Minimality.cross a b, Minimality.cross a b⟫ := by
  crd; ring

theorem cross_zero_left' (n : ℝ³) : Minimality.cross 0 n = 0 := by
  ext i; fin_cases i <;> simp [Minimality.cross]

/-- **Four sign patterns (A387 section 0).**  For independent `a, b` and `N != 0` there is `v` with
`<N, v> > 0` and `<a, v>`, `<b, v>` of the same strict sign.  (`N` need not lie in `span(a, b)^perp`.) -/
theorem exists_v1 (a b N : ℝ³) (hc : Minimality.cross a b ≠ 0) (hN : N ≠ 0) :
    ∃ v : ℝ³, 0 < ⟪N, v⟫ ∧ ((0 < ⟪a, v⟫ ∧ 0 < ⟪b, v⟫) ∨ (⟪a, v⟫ < 0 ∧ ⟪b, v⟫ < 0)) := by
  have hd : 0 < ⟪Minimality.cross a b, Minimality.cross a b⟫ := real_inner_self_pos.mpr hc
  have hac : ⟪a, Minimality.cross a b⟫ = 0 := by
    rw [real_inner_comm]; exact inner_cross_left a b
  have hbc : ⟪b, Minimality.cross a b⟫ = 0 := by
    rw [real_inner_comm]; exact inner_cross_right a b
  have key : ∀ s1 s2 k : ℝ, ⟪a, s1 • Minimality.cross b (Minimality.cross a b) +
        s2 • Minimality.cross (Minimality.cross a b) a + k • Minimality.cross a b⟫ =
        s1 * ⟪Minimality.cross a b, Minimality.cross a b⟫ ∧
      ⟪b, s1 • Minimality.cross b (Minimality.cross a b) +
        s2 • Minimality.cross (Minimality.cross a b) a + k • Minimality.cross a b⟫ =
        s2 * ⟪Minimality.cross a b, Minimality.cross a b⟫ ∧
      ⟪N, s1 • Minimality.cross b (Minimality.cross a b) +
        s2 • Minimality.cross (Minimality.cross a b) a + k • Minimality.cross a b⟫ =
        s1 * ⟪N, Minimality.cross b (Minimality.cross a b)⟫ +
          s2 * ⟪N, Minimality.cross (Minimality.cross a b) a⟫ + k * ⟪N, Minimality.cross a b⟫ := by
    intro s1 s2 k
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [inner_add_right, real_inner_smul_right, du_aa, du_ba, du_ab, du_bb, hac, hbc] <;> ring
  set d := ⟪Minimality.cross a b, Minimality.cross a b⟫ with hdd
  set e1 := ⟪N, Minimality.cross b (Minimality.cross a b)⟫ with he1
  set e2 := ⟪N, Minimality.cross (Minimality.cross a b) a⟫ with he2
  set e3 := ⟪N, Minimality.cross a b⟫ with he3
  have pick : ∀ s1 s2 k : ℝ, 0 < s1 → 0 < s2 → 0 < s1 * e1 + s2 * e2 + k * e3 → ∃ v : ℝ³,
      0 < ⟪N, v⟫ ∧ ((0 < ⟪a, v⟫ ∧ 0 < ⟪b, v⟫) ∨ (⟪a, v⟫ < 0 ∧ ⟪b, v⟫ < 0)) := by
    intro s1 s2 k h1 h2 h3
    obtain ⟨k1, k2, k3⟩ := key s1 s2 k
    exact ⟨_, by rw [k3]; exact h3, Or.inl ⟨by rw [k1]; positivity, by rw [k2]; positivity⟩⟩
  have pick' : ∀ s1 s2 k : ℝ, 0 < s1 → 0 < s2 → 0 < -(s1 * e1 + s2 * e2 + k * e3) → ∃ v : ℝ³,
      0 < ⟪N, v⟫ ∧ ((0 < ⟪a, v⟫ ∧ 0 < ⟪b, v⟫) ∨ (⟪a, v⟫ < 0 ∧ ⟪b, v⟫ < 0)) := by
    intro s1 s2 k h1 h2 h3
    obtain ⟨k1, k2, k3⟩ := key (-s1) (-s2) (-k)
    refine ⟨(-s1) • Minimality.cross b (Minimality.cross a b) +
        (-s2) • Minimality.cross (Minimality.cross a b) a + (-k) • Minimality.cross a b, ?_,
        Or.inr ⟨?_, ?_⟩⟩
    · rw [k3]; linarith
    · rw [k1]; nlinarith
    · rw [k2]; nlinarith
  by_cases c1 : 0 < 2 * e1 + e2
  · exact pick 2 1 0 (by norm_num) (by norm_num) (by linarith)
  by_cases c2 : 0 < e1 + 2 * e2
  · exact pick 1 2 0 (by norm_num) (by norm_num) (by linarith)
  by_cases c3 : 2 * e1 + e2 < 0
  · exact pick' 2 1 0 (by norm_num) (by norm_num) (by linarith)
  by_cases c4 : e1 + 2 * e2 < 0
  · exact pick' 1 2 0 (by norm_num) (by norm_num) (by linarith)
  have z1 : e1 = 0 := by linarith [not_lt.1 c1, not_lt.1 c2, not_lt.1 c3, not_lt.1 c4]
  have z2 : e2 = 0 := by linarith [not_lt.1 c1, not_lt.1 c2, not_lt.1 c3, not_lt.1 c4]
  have z3 : e3 ≠ 0 := by
    intro z3
    have := expand_dual a b N
    rw [← hdd, ← he1, ← he2, ← he3, z1, z2, z3] at this
    simp only [zero_smul, add_zero] at this
    rcases smul_eq_zero.mp this with h | h
    · exact hd.ne' h
    · exact hN h
  exact pick 1 1 e3 (by norm_num) (by norm_num) (by rw [z1, z2]; nlinarith [sq_pos_of_ne_zero z3])

theorem cross_ne_of (W v1 a : ℝ³) (hW : W ≠ 0) (hWa : ⟪a, W⟫ = 0) (hav : ⟪a, v1⟫ ≠ 0) :
    Minimality.cross W v1 ≠ 0 := by
  intro hz
  have h1 := inner_cross_cross' W v1 W a
  have hWW : 0 < ⟪W, W⟫ := real_inner_self_pos.mpr hW
  have e1 : ⟪W, a⟫ = 0 := by rw [real_inner_comm]; exact hWa
  have e2 : ⟪v1, a⟫ = ⟪a, v1⟫ := real_inner_comm _ _
  rw [hz, inner_zero_left, e1, e2] at h1
  have : ⟪W, W⟫ * ⟪a, v1⟫ = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact hWW.ne' h
  · exact hav h

/-! ### 2. Unimodality at the decreasing order `z6 < z2 < z0` -/

set_option maxHeartbeats 8000000 in
/-- Rim `0-2-6-3-4` with `z6 < z2 < z0 < z4 < z3`. -/
theorem uniQ3d {α : Type*} [LinearOrder α] (f : ZMod 5 → α) (hf : Function.Injective f)
    (h10 : f 1 < f 0) (h21 : f 2 < f 1) (h04 : f 0 < f 4) : UniC f :=
  uniP3 f hf h10 h21 (fun h => absurd h.1 (not_lt.2 h04.le))

/-- **`BoxL2` at the decreasing view.**  As `boxA_view`, with `z6 < z2 < z0 < z4` (`z4 < z3` is not needed). -/
theorem boxA_view_dec (F : S0xFac 9 s0x_S24 x) (u v1 v2 : ℝ³) (hu : u ≠ 0)
    (hd : Minimality.det3 u v1 v2 ≠ 0)
    (fN0 : LexPos3 (-⟪F.N 0, u⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, v2⟫))
    (fN2 : LexPos3 ⟪F.N 2, u⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, v2⟫)
    (fN4 : LexPos3 (-⟪F.N 4, u⟫) (-⟪F.N 4, v1⟫) (-⟪F.N 4, v2⟫))
    (fN5 : LexPos3 (-⟪F.N 5, u⟫) (-⟪F.N 5, v1⟫) (-⟪F.N 5, v2⟫))
    (fN7 : LexPos3 ⟪F.N 7, u⟫ ⟪F.N 7, v1⟫ ⟪F.N 7, v2⟫)
    (fN3 : LexPos3 ⟪F.N 3, u⟫ ⟪F.N 3, v1⟫ ⟪F.N 3, v2⟫)
    (o20 : zl u v1 v2 (x 2) < zl u v1 v2 (x 0)) (o62 : zl u v1 v2 (x 6) < zl u v1 v2 (x 2))
    (o04 : zl u v1 v2 (x 0) < zl u v1 v2 (x 4)) :
    IsRupert (univ.image x) := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  set zz : Fin 7 → Lex (ℝ × Lex (ℝ × ℝ)) := fun i => zl u v1 v2 (x i) with hzz
  have hzinj : ∀ i j : Fin 7, zz i = zz j → i = j := fun i j h => hinj (zl_inj' hd h)
  rcases LPv_trich u v1 v2 (F.N 8) with h8 | h8 | h8
  · exact v012_rim0264 F _ _ _ hu fN0 fN5 fN4 fN2 fN7 h8 fN3
      (uniP1 (fun i : ZMod 4 => zz ((![0, 2, 6, 4] : ZMod 4 → Fin 7) i))
        (inj_rim (by decide : Function.Injective (![0, 2, 6, 4] : ZMod 4 → Fin 7)) zz hzinj) o20 o62)
  · exact v012_rim02634 F _ _ _ hu fN0 fN5 (lneg_of_LPv h8) fN4 fN2 fN7 fN3
      (uniQ3d (fun i : ZMod 5 => zz ((![0, 2, 6, 3, 4] : ZMod 5 → Fin 7) i))
        (inj_rim (by decide : Function.Injective (![0, 2, 6, 3, 4] : ZMod 5 → Fin 7)) zz hzinj) o20
        o62 o04)
  · exact (n8_ne F (zv_zero hd h8.1 h8.2.1 h8.2.2)).elim

/-! ### 3. The tie `<x2 - x6, W> = 0` of `RN7m13_5` -/

/-- **A387 section 0.**  The tie `<x2 - x6, W> = 0` (with `<x2 - x0, W> = 0 = <N2, W>`) is closed: choose
`v1` with `<N2, v1> > 0` and `<x2 - x0, v1>`, `<x6 - x2, v1>` of the same strict sign, and use the
rims `0-2-6-4` / `0-2-6-3-4` at `(W, v1, W x v1)`. -/
theorem rn7_closed_tie (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : RN7 x F) (hb7 : 0 < ⟪F.N 7, -F.N 0⟫) (h4W : ⟪F.N 4, V025v x F⟫ < 0)
    (h3W : 0 < ⟪F.N 3, V025v x F⟫)
    (hz26 : ⟪x 2 - x 6, V025v x F⟫ = 0) (hz40 : 0 < ⟪x 4 - x 0, V025v x F⟫)
    (hz43 : ⟪x 4 - x 3, V025v x F⟫ < 0) : IsRupert (univ.image x) := by
  have hch := chamber24_of_hole hCR
  have hO : OB1 x := hCR.1
  have B := base_of_ob1 F hO
  obtain ⟨_, h7, _, _, _, _, _, hh3, _⟩ := hRN
  have hMne := B.hMpos.ne'
  have hh5 : 1 < h012 x 5 := by
    rcases l2_strict F hMne hch (fr_of_chamber hch) with h | h
    · rw [B.hh2] at h; exact h
    · linarith
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hτ := tau025_pos F hch hO hh5
  have hN0W := n0_W F hch hO hh5
  have hN2W := n2_W F hch hO hh5
  have hN5W := n5_W F hch hO hh5
  have hN7W : 0 < ⟪F.N 7, V025v x F⟫ := by rw [n7_W F h7]; exact mul_pos hτ hb7
  have hN2N0 := n2_n0_neg F hch hO hh5
  have hu : V025v x F ≠ 0 := fun h => by rw [h, inner_zero_right] at hN0W; exact lt_irrefl _ hN0W
  set W := V025v x F with hW
  have tie : ⟪x 2 - x 0, W⟫ = 0 := by
    rw [hW, diff_W F hO 0 2, B.hh0, B.hh2, B.hY02, B.hY22]; ring
  have tie' : ⟪x 6 - x 2, W⟫ = 0 := by
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_left, hz26, neg_zero]
  have hN2ne : F.N 2 ≠ 0 := fun h => by rw [h, inner_zero_left] at hN2N0; exact lt_irrefl _ hN2N0
  have hNa : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]; ring
  have hNb : ⟪F.N 2, x 6 - x 2⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 2 (by decide)]; have := F.neg 2 6 (by decide); linarith
  have ha0 : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  have hcab : Minimality.cross (x 2 - x 0) (x 6 - x 2) ≠ 0 := by
    intro hz
    have h := cross_cross_eq (x 2 - x 0) (x 6 - x 2) (F.N 2)
    rw [hz, cross_zero_left', real_inner_comm, hNa, zero_smul, zero_sub] at h
    have h2 : ⟪x 6 - x 2, F.N 2⟫ • (x 2 - x 0) = 0 := by
      have := h.symm; rwa [neg_eq_zero] at this
    rcases smul_eq_zero.mp h2 with h3 | h3
    · rw [real_inner_comm] at h3; linarith
    · exact ha0 h3
  obtain ⟨v1, hNv, hsg⟩ := exists_v1 _ _ _ hcab hN2ne
  have hav : ⟪x 2 - x 0, v1⟫ ≠ 0 := by rcases hsg with h | h <;> [exact h.1.ne'; exact h.1.ne]
  have hcr : Minimality.cross W v1 ≠ 0 := cross_ne_of W v1 _ hu tie hav
  have hd : Minimality.det3 W v1 (Minimality.cross W v1) ≠ 0 := by
    have : Minimality.det3 W v1 (Minimality.cross W v1) =
        ⟪Minimality.cross W v1, Minimality.cross W v1⟫ := rfl
    rw [this]; exact (real_inner_self_pos.mpr hcr).ne'
  have fN0 : LexPos3 (-⟪F.N 0, W⟫) (-⟪F.N 0, v1⟫) (-⟪F.N 0, Minimality.cross W v1⟫) :=
    Or.inl (neg_pos.2 hN0W)
  have fN2 : LexPos3 ⟪F.N 2, W⟫ ⟪F.N 2, v1⟫ ⟪F.N 2, Minimality.cross W v1⟫ :=
    Or.inr ⟨hN2W, Or.inl hNv⟩
  have fN4 : LexPos3 (-⟪F.N 4, W⟫) (-⟪F.N 4, v1⟫) (-⟪F.N 4, Minimality.cross W v1⟫) :=
    Or.inl (neg_pos.2 h4W)
  have fN5 : LexPos3 (-⟪F.N 5, W⟫) (-⟪F.N 5, v1⟫) (-⟪F.N 5, Minimality.cross W v1⟫) :=
    Or.inl (neg_pos.2 hN5W)
  have fN7 : LexPos3 ⟪F.N 7, W⟫ ⟪F.N 7, v1⟫ ⟪F.N 7, Minimality.cross W v1⟫ := Or.inl hN7W
  have fN3 : LexPos3 ⟪F.N 3, W⟫ ⟪F.N 3, v1⟫ ⟪F.N 3, Minimality.cross W v1⟫ := Or.inl h3W
  have o04 : zl W v1 (Minimality.cross W v1) (x 0) < zl W v1 (Minimality.cross W v1) (x 4) :=
    (LPv_iff_lt _ _ _ _ _).1 (Or.inl hz40)
  have o43 : zl W v1 (Minimality.cross W v1) (x 4) < zl W v1 (Minimality.cross W v1) (x 3) :=
    (LPv_iff_lt _ _ _ _ _).1 (Or.inl (by rw [show x 3 - x 4 = -(x 4 - x 3) by abel, inner_neg_left]; linarith))
  rcases hsg with ⟨hp1, hp2⟩ | ⟨hm1, hm2⟩
  · have o02 : zl W v1 (Minimality.cross W v1) (x 0) < zl W v1 (Minimality.cross W v1) (x 2) :=
      (LPv_iff_lt _ _ _ _ _).1 (Or.inr ⟨tie, Or.inl hp1⟩)
    have o26 : zl W v1 (Minimality.cross W v1) (x 2) < zl W v1 (Minimality.cross W v1) (x 6) :=
      (LPv_iff_lt _ _ _ _ _).1 (Or.inr ⟨tie', Or.inl hp2⟩)
    exact boxA_view F W v1 _ hu hd fN0 fN2 fN4 fN5 fN7 fN3 o02 o26 o04 o43
  · have o20 : zl W v1 (Minimality.cross W v1) (x 2) < zl W v1 (Minimality.cross W v1) (x 0) :=
      (LPv_iff_lt _ _ _ _ _).1 (Or.inr ⟨by rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_left, tie, neg_zero],
        Or.inl (by rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_left]; linarith)⟩)
    have o62 : zl W v1 (Minimality.cross W v1) (x 6) < zl W v1 (Minimality.cross W v1) (x 2) :=
      (LPv_iff_lt _ _ _ _ _).1 (Or.inr ⟨by rw [show x 2 - x 6 = -(x 6 - x 2) by abel, inner_neg_left, tie', neg_zero],
        Or.inl (by rw [show x 2 - x 6 = -(x 6 - x 2) by abel, inner_neg_left]; linarith)⟩)
    exact boxA_view_dec F W v1 _ hu hd fN0 fN2 fN4 fN5 fN7 fN3 o20 o62 o04

/-! ### 4. The circle-236 view at `z2 = z6` (A387 section 1 / 2a) -/

/-- Peak-free cycle conclusion in the form used by the `W7Mid` rim lemmas. -/
def HUni {k : ℕ} {α : Type*} [LinearOrder α] (f : ZMod k → α) : Prop :=
  ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p → f i < f (i - 1) ∨ f i < f (i + 1)

set_option hygiene false in
macro "huni4_close" p:term : tactic => `(tactic| (
  have t : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have e0 : (0 : ZMod 4) - 1 = 3 := by decide
  have e1 : (1 : ZMod 4) - 1 = 0 := by decide
  have e2 : (2 : ZMod 4) - 1 = 1 := by decide
  have e3 : (3 : ZMod 4) - 1 = 2 := by decide
  have f0 : (0 : ZMod 4) + 1 = 1 := by decide
  have f1 : (1 : ZMod 4) + 1 = 2 := by decide
  have f2 : (2 : ZMod 4) + 1 = 3 := by decide
  have f3 : (3 : ZMod 4) + 1 = 0 := by decide
  refine ⟨$p, fun i hi => ?_⟩
  rcases t i with rfl | rfl | rfl | rfl <;> simp only [e0, e1, e2, e3, f0, f1, f2, f3] <;>
    first | exact absurd rfl hi | (left; order) | (right; order)))

/-- 4-cycle, tie edge `1 2`, opposite edge `3 0`: `f1 < f2` and `f0 < f3`. -/
theorem huni4_A {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (hf : Function.Injective f)
    (h1 : f 1 < f 2) (h0 : f 0 < f 3) : HUni f := by
  have n : f 2 ≠ f 3 := fun e => absurd (hf e) (by decide)
  unfold HUni
  rcases lt_or_gt_of_ne n with h | h
  · huni4_close 3
  · huni4_close 2

/-- 4-cycle, tie edge `1 2`, opposite edge `3 0`: `f2 < f1` and `f3 < f0`. -/
theorem huni4_B {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (hf : Function.Injective f)
    (h1 : f 2 < f 1) (h0 : f 3 < f 0) : HUni f := by
  have n : f 0 ≠ f 1 := fun e => absurd (hf e) (by decide)
  unfold HUni
  rcases lt_or_gt_of_ne n with h | h
  · huni4_close 1
  · huni4_close 0

/-- 4-cycle, tie edge `2 3`, opposite edge `0 1`: `f2 < f3` and `f1 < f0`, or the reverse. -/
theorem huni4_C {α : Type*} [LinearOrder α] (f : ZMod 4 → α) (hf : Function.Injective f)
    (h : (f 2 < f 3 ∧ f 1 < f 0) ∨ (f 3 < f 2 ∧ f 0 < f 1)) : HUni f := by
  have n : f 0 ≠ f 3 := fun e => absurd (hf e) (by decide)
  have n' : f 1 ≠ f 2 := fun e => absurd (hf e) (by decide)
  unfold HUni
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases lt_or_gt_of_ne n with h | h
    · huni4_close 3
    · huni4_close 0
  · rcases lt_or_gt_of_ne n' with h | h
    · huni4_close 2
    · huni4_close 1

set_option hygiene false in
macro "huni5_close" p:term : tactic => `(tactic| (
  have t : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have e0 : (0 : ZMod 5) - 1 = 4 := by decide
  have e1 : (1 : ZMod 5) - 1 = 0 := by decide
  have e2 : (2 : ZMod 5) - 1 = 1 := by decide
  have e3 : (3 : ZMod 5) - 1 = 2 := by decide
  have e4 : (4 : ZMod 5) - 1 = 3 := by decide
  have f0 : (0 : ZMod 5) + 1 = 1 := by decide
  have f1 : (1 : ZMod 5) + 1 = 2 := by decide
  have f2 : (2 : ZMod 5) + 1 = 3 := by decide
  have f3 : (3 : ZMod 5) + 1 = 4 := by decide
  have f4 : (4 : ZMod 5) + 1 = 0 := by decide
  refine ⟨$p, fun i hi => ?_⟩
  rcases t i with rfl | rfl | rfl | rfl | rfl <;> simp only [e0, e1, e2, e3, e4, f0, f1, f2, f3, f4] <;>
    first | exact absurd rfl hi | (left; order) | (right; order)))

/-- 5-cycle `0 1 2 3 4`, tie edge `2 3` broken upwards: `f1 < f0`, `f2 < f3 < f4`. -/
theorem huni5_I {α : Type*} [LinearOrder α] (f : ZMod 5 → α) (hf : Function.Injective f)
    (h1 : f 1 < f 0) (h2 : f 2 < f 3) (h3 : f 3 < f 4) : HUni f := by
  have n : f 0 ≠ f 4 := fun e => absurd (hf e) (by decide)
  unfold HUni
  rcases lt_or_gt_of_ne n with h | h
  · huni5_close 4
  · huni5_close 0

/-- 5-cycle, tie edge `2 3` broken downwards: `f3 < f2 < f1`, `f4 < f0`. -/
theorem huni5_II {α : Type*} [LinearOrder α] (f : ZMod 5 → α) (hf : Function.Injective f)
    (h1 : f 3 < f 2) (h2 : f 2 < f 1) (h3 : f 4 < f 0) : HUni f := by
  have n : f 0 ≠ f 1 := fun e => absurd (hf e) (by decide)
  unfold HUni
  rcases lt_or_gt_of_ne n with h | h
  · huni5_close 1
  · huni5_close 0

theorem d26_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ :=
  real_inner_self_pos.mpr (sub_ne_zero.mpr (Minimality.H24.SAT.inj_of_fac F |>.ne (by decide)))

theorem zlw_26_lt (F : S0xFac 9 s0x_S24 x) {t : ℝ} (hz : zt x t 2 = zt x t 6) :
    zlw x 1 t 6 < zlw x 1 t 2 ∧ zlw x (-1) t 2 < zlw x (-1) t 6 := by
  have hD := d26_pos F
  constructor
  · apply zlw_eq0_lt1 hz.symm
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_left]; linarith
  · apply zlw_eq0_lt1 hz
    linarith

/-- **Left regime (rim `0-6-2-5`), A387 section 1.**  `0 < t < t4`, `z2 = z6`, `z0 != z5`: Rupert, with
no further depth inequality. -/
theorem t26_left (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {t : ℝ} (h0 : 0 < t) (h6 : t6 x < t)
    (h4 : t < t4 x) (h8 : t < t8 x) (hz : zt x t 2 = zt x t 6) (hne : zt x t 0 ≠ zt x t 5) :
    IsRupert (univ.image x) := by
  obtain ⟨u1, u2⟩ := zlw_26_lt F hz
  have hinj : ∀ ε : ℝ, ε ≠ 0 → Function.Injective
      (fun i : ZMod 4 => zlw x ε t ((![0, 6, 2, 5] : ZMod 4 → Fin 7) i)) := fun ε hε i j hij => by
    by_contra hne'
    exact zlw_ne F hε t (fun h => hne' ((by decide : Function.Injective
      (![0, 6, 2, 5] : ZMod 4 → Fin 7)) h)) hij
  rcases lt_or_gt_of_ne hne with h | h
  · exact isRupert_rim0625 F hC h0 h6 h4 h8
      (huni4_A _ (hinj 1 one_ne_zero) u1 (zlw_lt_of_zt_lt 1 t h))
  · exact isRupert_rim0625 F hC h0 h6 h4 h8
      (huni4_B _ (hinj (-1) (by norm_num)) u2 (zlw_lt_of_zt_lt (-1) t h))

/-- **Right regime (rim `0-4-6-2`).**  `t2 < t < o3`, `z2 = z6`, `z0 != z4`: Rupert. -/
theorem t26_right (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {t : ℝ} (h2 : t2 x < t) (h6 : t6 x < t)
    (ho : t < omega3 x) (h8 : t < t8 x) (hz : zt x t 2 = zt x t 6) (hne : zt x t 0 ≠ zt x t 4) :
    IsRupert (univ.image x) := by
  obtain ⟨u1, u2⟩ := zlw_26_lt F hz
  have hinj : ∀ ε : ℝ, ε ≠ 0 → Function.Injective
      (fun i : ZMod 4 => zlw x ε t ((![0, 4, 6, 2] : ZMod 4 → Fin 7) i)) := fun ε hε i j hij => by
    by_contra hne'
    exact zlw_ne F hε t (fun h => hne' ((by decide : Function.Injective
      (![0, 4, 6, 2] : ZMod 4 → Fin 7)) h)) hij
  rcases lt_or_gt_of_ne hne with h | h
  · exact isRupert_rim0462 F hC h2 h6 ho h8
      (huni4_C _ (hinj (-1) (by norm_num)) (Or.inr ⟨u2, zlw_lt_of_zt_lt (-1) t h⟩))
  · exact isRupert_rim0462 F hC h2 h6 ho h8
      (huni4_C _ (hinj 1 one_ne_zero) (Or.inl ⟨u1, zlw_lt_of_zt_lt 1 t h⟩))

/-- **Middle regime (rim `0-4-6-2-5`).**  `t4 < t < t2`, `z2 = z6`, and
`(z4 < z0 and z2 < z5)` or `(z5 < z0 and z6 < z4)`: Rupert. -/
theorem t26_mid (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {t : ℝ} (h4 : t4 x < t) (h6 : t6 x < t)
    (h2 : t < t2 x) (h8 : t < t8 x) (hz : zt x t 2 = zt x t 6)
    (hc : (zt x t 4 < zt x t 0 ∧ zt x t 2 < zt x t 5) ∨ (zt x t 5 < zt x t 0 ∧ zt x t 6 < zt x t 4)) :
    IsRupert (univ.image x) := by
  obtain ⟨u1, u2⟩ := zlw_26_lt F hz
  have hinj : ∀ ε : ℝ, ε ≠ 0 → Function.Injective
      (fun i : ZMod 5 => zlw x ε t ((![0, 4, 6, 2, 5] : ZMod 5 → Fin 7) i)) := fun ε hε i j hij => by
    by_contra hne'
    exact zlw_ne F hε t (fun h => hne' ((by decide : Function.Injective
      (![0, 4, 6, 2, 5] : ZMod 5 → Fin 7)) h)) hij
  rcases hc with ⟨a, b⟩ | ⟨a, b⟩
  · exact isRupert_rim04625 F hC h4 h6 h2 h8
      (huni5_I _ (hinj 1 one_ne_zero) (zlw_lt_of_zt_lt 1 t a) u1 (zlw_lt_of_zt_lt 1 t b))
  · exact isRupert_rim04625 F hC h4 h6 h2 h8
      (huni5_II _ (hinj (-1) (by norm_num)) u2 (zlw_lt_of_zt_lt (-1) t b) (zlw_lt_of_zt_lt (-1) t a))

/-- **The `t26` good set (A387 sections 1, 2a).**  A circle parameter `t` in the window
`(max(0, t6), min(t8, o3))` with `z2 = z6`, and the rim condition of the regime of `t`. -/
def T26Good (x : Fin 7 → ℝ³) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t6 x < t ∧ t < t8 x ∧ t < omega3 x ∧ zt x t 2 = zt x t 6 ∧
    ((t < t4 x ∧ zt x t 0 ≠ zt x t 5) ∨
     (t4 x < t ∧ t < t2 x ∧ ((zt x t 4 < zt x t 0 ∧ zt x t 2 < zt x t 5) ∨
        (zt x t 5 < zt x t 0 ∧ zt x t 6 < zt x t 4))) ∨
     (t2 x < t ∧ zt x t 0 ≠ zt x t 4))

theorem isRupert_of_t26Good (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h : T26Good x) :
    IsRupert (univ.image x) := by
  obtain ⟨t, h0, h6, h8, ho, hz, hc⟩ := h
  rcases hc with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b⟩
  · exact t26_left F hC h0 h6 a h8 hz b
  · exact t26_mid F hC a h6 b h8 hz c
  · exact t26_right F hC a h6 ho h8 hz b

/-! ### 5. The corner `B1LCorner6` and the assembly -/

/-- The tie `<x2 - x6, W> = 0` with the side conditions of `rn7_closed_tie`. -/
def RN7TieClosed (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 7, -F.N 0⟫ ∧ ⟪F.N 4, V025v x F⟫ < 0 ∧ 0 < ⟪F.N 3, V025v x F⟫ ∧
    ⟪x 2 - x 6, V025v x F⟫ = 0 ∧ 0 < ⟪x 4 - x 0, V025v x F⟫ ∧ ⟪x 4 - x 3, V025v x F⟫ < 0

/-- **`RN7m13_6`**: `RN7m13_5` minus the closed tie and the `t26` good set. -/
def RN7m13_6 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  RN7m13_5 x F ∧ ¬ RN7TieClosed x F ∧ ¬ T26Good x

/-- **`RH4Rem6`**: `RH4Rem` minus the `t26` good set (view R1 of A387 section 2a). -/
def RH4Rem6 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop := RH4Rem x F ∧ ¬ T26Good x

/-- **`RN7m13_5` reduces to strict half B.** -/
theorem rn7m13_6_halfB {F : S0xFac 9 s0x_S24 x} (hh : RN7m13_6 x F) (hb7 : 0 < ⟪F.N 7, -F.N 0⟫)
    (h4W : ⟪F.N 4, V025v x F⟫ < 0) (h3W : 0 < ⟪F.N 3, V025v x F⟫)
    (hz43 : ⟪x 4 - x 3, V025v x F⟫ < 0) : ⟪x 4 - x 0, V025v x F⟫ ≤ 0 := by
  by_contra hc
  push Not at hc
  rcases rn7m13_5_split hh.1 hb7 h4W h3W hz43 with h | h
  · linarith
  · exact hh.2.1 ⟨hb7, h4W, h3W, h, hc, hz43⟩

/-- **`B1LCorner6`**: `RN7m13_6 ∨ RH4Rem6`. -/
def B1LCorner6 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop := RN7m13_6 x F ∨ RH4Rem6 x F

theorem b1l_closed6 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL1b : BoxL1b x F) (hc : ¬ B1LCorner6 x F) : IsRupert (univ.image x) := by
  by_contra hR
  have hC := cbarIn_of_coreRestDomain hCR
  have hT : ¬ T26Good x := fun h => hR (isRupert_of_t26Good F hC h)
  have h5 : B1LCorner5 x F := by
    by_contra h
    exact hR (b1l_closed5 F hCR hL1b h)
  apply hc
  rcases h5 with hrn | hrh
  · left
    refine ⟨hrn, fun ⟨a, b, c, d, e, f⟩ => hR ?_, hT⟩
    exact rn7_closed_tie F hCR hrn.1.1 a b c d e f
  · exact Or.inr ⟨hrh, hT⟩

/-- **Open corner (left), A387.** -/
def G13TieB1L_open6 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxL1b x F → (H3_num x ≤ 0 ∨ H4_num x ≤ 0) → LC012Tie x F → B1LCorner6 x F →
    G13b1 (x ∘ pi24) (sym24 F)

/-- **Open corner (right, mirror), A387.** -/
def G13TieB1R_open6 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), G13Hyp x F s t →
    BoxR1b x F → (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0) →
    LC012Tie (x ∘ pi24) (sym24 F) → B1LCorner6 (x ∘ pi24) (sym24 F) → G13b1 x F

theorem open5_of_open6L (h : G13TieB1L_open6) : G13TieB1L_open5 := by
  intro x F s t hh hbox hH ht hc5
  by_cases hc : B1LCorner6 x F
  · exact h x F s t hh hbox hH ht hc
  · exact (hh.1.2.2.2.2.2.2.2 (Or.inl (b1l_closed6 F hh.1 hbox hc))).elim

theorem open5_of_open6R (h : G13TieB1R_open6) : G13TieB1R_open5 := by
  intro x F s t hh hbox hH ht hc5
  by_cases hc : B1LCorner6 (x ∘ pi24) (sym24 F)
  · exact h x F s t hh hbox hH ht hc
  · have hR : ¬ IsRupert (univ.image x) := fun h => hh.1.2.2.2.2.2.2.2 (Or.inl h)
    exact (hR (isRupert_of_comp_pi24 (b1l_closed6 (sym24 F) (coreRest_mirror hh.1 hR) hbox hc))).elim

/-- **Assembly 10.**  `ChainTailG13_leaf2` from the two A387 corner Props. -/
theorem chainTailG13_leaf2_of_props10 (hL : G13TieB1L_open6) (hR : G13TieB1R_open6) :
    ChainTailG13_leaf2 :=
  chainTailG13_leaf2_of_props9 (open5_of_open6L hL) (open5_of_open6R hR)

end Minimality.G13Corner6Proof
