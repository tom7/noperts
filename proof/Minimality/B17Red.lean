module

public import Minimality.B17Asm

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17 Minimality.B17S9 Minimality.B17Asm Minimality.FootView025

namespace Minimality.B17Red

variable {x : Fin 7 → ℝ³}

/-! ## 1. sector 05: rim 04625, tilts (N, M, -E), up {3,6,7,8} -/

def rimN : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
theorem rimN_inj : Function.Injective rimN := by decide
theorem rimN_cyc : S0xCycUD s0x_S24 rimN {3, 6, 7, 8} {0, 1, 2, 4, 5} := by decide +kernel

theorem key_rimN (w : ℝ³) (i : ZMod 5) :
    ![0, ⟪x 4 - x 0, w⟫, ⟪x 6 - x 0, w⟫, ⟪x 2 - x 0, w⟫, ⟪x 5 - x 0, w⟫] i =
      ⟪x (rimN i), w⟫ - ⟪x 0, w⟫ := by
  rcases cases5 i with rfl | rfl | rfl | rfl | rfl <;> simp [rimN, inner_sub_left]

/-- pure order lemma: (6a) or (6b) with `b5 > 0` gives strict unimodality of `0, b4, b6, b2, b5`. -/
theorem robUni05 {b2 b4 b5 b6 : ℝ} (hb5 : 0 < b5) (h46 : b4 < b6)
    (h : b6 < b2 ∨ b5 < b2) : RobUni (fun i : ZMod 5 => ![0, b4, b6, b2, b5] i) := by
  apply ru5_of
  rcases h with h | h <;> rcases lt_or_ge b4 0 with h4 | h4 <;>
    rcases lt_or_ge b5 b2 with h5 | h5 <;> rcases lt_or_ge b6 b2 with h6 | h6 <;>
    (repeat' apply And.intro) <;> (rintro ⟨e1, e2, e3, e4⟩; linarith)

theorem sector05_lexAny (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hs : s ≤ 1)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (h46 : ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 6 - x 0, x 5 - x 0⟫)
    (h : ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫ ∨
      ⟪x 5 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫) : Gen.LexAny F := by
  refine VVFree.lexAny_of_lexView F (by norm_num) rimN_inj rimN_cyc (x 5 - x 0) (x 4 - x 0)
    (-(x 2 - x 0)) ?_ ?_ (robUni_rel _ _ (fun i => key_rimN _ i) (robUni05 (inner_F5_pos F) h46 h))
  · intro t' ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl
    · exact lp_tie2 (f5_n3 F) (f4_n3 F) (by rw [inner_neg_right]; linarith [C2Up025.e_n3 F])
    · exact lp_pos (f5_n6 F)
    · exact lp_pos h7
    · obtain ⟨-, h2, h3⟩ := n8_F5_sign F hx3 ht
      rcases hs.lt_or_eq with h' | h'
      · exact lp_pos (h2 h')
      · exact lp_tie (h3 h') (n8_F4_pos F)
  · intro t' ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg (f5_n0 F)
    · exact lp_neg (f5_n1 F)
    · exact Or.inr ⟨by rw [f5_n2 F, neg_zero], Or.inl (neg_pos.2 (f4_n2 F))⟩
    · exact lp_neg (f5_n4 F)
    · exact lp_neg h5


/-! ## 2. gate (23): `i > k ∧ K <= L => LexAny` via (B6, -B), rim 01234 -/

/-- scalar core.  `aa=<A,A>, ab=<A,B>, ac=<A,C>, bb, bc, cc` with `A=x0-x1, B=x2-x1, C=x6-x1`
(so `g=aa, i=-ab, j=-ac, k=-bc, X=bb, Y=cc`). -/
theorem gate_scalar {aa ab ac bb bc cc p q r w : ℝ} (hp : 0 < p) (hq : q ≤ 1) (hw0 : 0 < w)
    (hwp : w * p = q + r - 1) (h19 : aa - ac ≤ w * (cc - ac)) (hcrown : w * (bb - ab) < aa - ab)
    (hCS : ab ^ 2 < aa * bb) (haa : 0 < aa) (hbb : 0 < bb) (hr : 0 < r)
    (hik : ab < bc) (hk0 : bc ≤ 0) (hj0 : ac ≤ 0) :
    0 < aa - ac ∧ 0 < bc - ab ∧ 0 ≤ p * (ac - aa) + (q - 1) * (bc - ab) + r * (cc - ac) ∧
      0 < -(p * ab + (q - 1) * bb + r * bc) := by
  have key : 0 < (aa + w * ab) * (aa - ab) := by
    have e : (aa + w * ab) * (aa - ab) = aa * ((aa - ab) - w * (bb - ab)) + w * (aa * bb - ab ^ 2) := by ring
    rw [e]
    exact add_pos (mul_pos haa (by linarith)) (mul_pos hw0 (by linarith))
  have hgi : 0 < aa + w * ab := (pos_iff_pos_of_mul_pos key).2 (by linarith)
  have hH : -ab < cc - ac := by
    by_contra h; push Not at h
    nlinarith [mul_le_mul_of_nonneg_left h hw0.le]
  have h1 : p * (aa - ac) ≤ (q + r - 1) * (cc - ac) := by
    calc p * (aa - ac) ≤ p * (w * (cc - ac)) := mul_le_mul_of_nonneg_left h19 hp.le
      _ = (w * p) * (cc - ac) := by ring
      _ = _ := by rw [hwp]
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 hq) (show (0:ℝ) ≤ (cc - ac) - (bc - ab) by linarith)]
  · nlinarith [mul_pos hp (show (0:ℝ) < -ab by linarith), mul_nonneg (sub_nonneg.2 hq) hbb.le,
      mul_nonneg hr.le (show (0:ℝ) ≤ -bc by linarith)]

def rimO : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
theorem rimO_inj : Function.Injective rimO := by decide
theorem rimO_cyc : S0xCycUD s0x_S24 rimO {1, 4, 5, 7, 8} {0, 2, 3, 6} := by decide +kernel

theorem id01 (A C : ℝ³) : ⟪-A, C - A⟫ = ⟪A, A⟫ - ⟪A, C⟫ := by
  simp only [inner_neg_left, inner_sub_right]; ring
theorem id12 (A B C : ℝ³) : ⟪B, C - A⟫ = ⟪B, C⟫ - ⟪A, B⟫ := by
  simp only [inner_sub_right, real_inner_comm A B]
theorem id23 (A B C : ℝ³) (p q r : ℝ) : ⟪p • A + (q - 1) • B + r • C, C - A⟫ =
    p * (⟪A, C⟫ - ⟪A, A⟫) + (q - 1) * (⟪B, C⟫ - ⟪A, B⟫) + r * (⟪C, C⟫ - ⟪A, C⟫) := by
  simp only [inner_add_left, real_inner_smul_left, inner_sub_right,
    real_inner_comm A C, real_inner_comm A B]
  ring
theorem idt23 (A B C : ℝ³) (p q r : ℝ) : ⟪p • A + (q - 1) • B + r • C, -B⟫ =
    -(p * ⟪A, B⟫ + (q - 1) * ⟪B, B⟫ + r * ⟪B, C⟫) := by
  simp only [inner_neg_right, inner_add_left, real_inner_smul_left, real_inner_comm B C]

theorem gate23_lexAny (F : S0xFac 9 s0x_S24 x) (p q r w : ℝ)
    (hx3 : x 3 - x 1 = p • (x 0 - x 1) + q • (x 2 - x 1) + r • (x 6 - x 1))
    (hp : 0 < p) (hq : q ≤ 1) (hr : 0 < r) (hw0 : 0 < w) (hwp : w * p = q + r - 1)
    (h19 : ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ ≤
      w * (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫))
    (hcrown : w * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) <
      ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫)
    (hCS : ⟪x 0 - x 1, x 2 - x 1⟫ ^ 2 < ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 2 - x 1, x 2 - x 1⟫)
    (hik : ⟪x 0 - x 1, x 2 - x 1⟫ < ⟪x 2 - x 1, x 6 - x 1⟫)
    (hk0 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0) (hj0 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0)
    (hKL : F.f 6 (x 6) ≤ F.f 6 (x 0)) (hl : F.f 4 (x 2) < F.f 4 (x 1)) : Gen.LexAny F := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have haa : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
  have hbb : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
  obtain ⟨s1, s2, s3, s4⟩ := gate_scalar hp hq hw0 hwp h19 hcrown hCS haa hbb hr hik hk0 hj0
  have fb : ∀ t, ⟪F.N t, x 6 - x 0⟫ = F.f t (x 6) - F.f t (x 0) := fun t => F.inner_sub t 6 0
  have fd : ∀ t, ⟪F.N t, -(x 2 - x 1)⟫ = -(F.f t (x 2) - F.f t (x 1)) := fun t => by
    rw [inner_neg_right, F.inner_sub]
  -- depth identities at b = x6 - x0
  have hb : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  have e01 : ⟪x 1, x 6 - x 0⟫ - ⟪x 0, x 6 - x 0⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [← inner_sub_left, hb, show x 1 - x 0 = -(x 0 - x 1) by abel]; exact id01 _ _
  have e12 : ⟪x 2, x 6 - x 0⟫ - ⟪x 1, x 6 - x 0⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by
    rw [← inner_sub_left, hb]; exact id12 _ _ _
  have h32 : x 3 - x 2 = p • (x 0 - x 1) + (q - 1) • (x 2 - x 1) + r • (x 6 - x 1) := by
    have : x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
    rw [this, hx3]; module
  have e23 : ⟪x 3, x 6 - x 0⟫ - ⟪x 2, x 6 - x 0⟫ =
      p * (⟪x 0 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 0 - x 1⟫) +
      (q - 1) * (⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫) +
      r * (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫) := by
    rw [← inner_sub_left, h32, hb]; exact id23 _ _ _ _ _ _
  have t23 : ⟪x 3, -(x 2 - x 1)⟫ - ⟪x 2, -(x 2 - x 1)⟫ =
      -(p * ⟪x 0 - x 1, x 2 - x 1⟫ + (q - 1) * ⟪x 2 - x 1, x 2 - x 1⟫ + r * ⟪x 2 - x 1, x 6 - x 1⟫) := by
    rw [← inner_sub_left, h32]; exact idt23 _ _ _ _ _ _
  have c0 : rimO ((0 : ℕ) : ZMod 5) = 0 := by decide
  have c1 : rimO ((1 : ℕ) : ZMod 5) = 1 := by decide
  have c2 : rimO ((2 : ℕ) : ZMod 5) = 2 := by decide
  have c3 : rimO ((3 : ℕ) : ZMod 5) = 3 := by decide
  refine gen_closer F rimO (by norm_num) rimO_inj _ _ rimO_cyc (x 6 - x 0) (-(x 2 - x 1)) (x 6 - x 0) ?_ ?_
    [(0, 1), (1, 2), (2, 3)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine lp_tie (by rw [fb, F.zero 1 6 (by decide), F.zero 1 0 (by decide)]; ring) ?_
      rw [fd, F.zero 1 1 (by decide)]; linarith [F.neg 1 2 (by decide)]
    · refine lp_tie (by rw [fb, F.zero 4 6 (by decide), F.zero 4 0 (by decide)]; ring) ?_
      rw [fd]; linarith
    · exact lp_pos (by rw [fb, F.zero 5 6 (by decide)]; linarith [F.neg 5 0 (by decide)])
    · exact lp_pos (by rw [fb, F.zero 7 6 (by decide)]; linarith [F.neg 7 0 (by decide)])
    · exact lp_pos (by rw [fb, F.zero 8 6 (by decide)]; linarith [F.neg 8 0 (by decide)])
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact lp_neg (by rw [fb, F.zero 0 0 (by decide)]; linarith [F.neg 0 6 (by decide)])
    · exact lp_neg (by rw [fb, F.zero 2 0 (by decide)]; linarith [F.neg 2 6 (by decide)])
    · exact lp_neg (by rw [fb, F.zero 3 0 (by decide)]; linarith [F.neg 3 6 (by decide)])
    · rcases hKL.lt_or_eq with h | h
      · exact lp_neg (by rw [fb]; linarith)
      · refine lp_tie (by rw [fb, h]; ring) ?_
        rw [fd, F.zero 6 2 (by decide)]; linarith [F.neg 6 1 (by decide)]
  · intro pr hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl
    · simp only [c0, c1]; exact ll_of_lt (by linarith)
    · simp only [c1, c2]; exact ll_of_lt (by linarith)
    · simp only [c2, c3]; exact ll_of_le_tie (by linarith) (by linarith)


/-! ## 3. sector 125 with tilts (N, E, M) -/

def rimW : ZMod 5 → Fin 7 := ![1, 2, 5, 3, 6]
def rimV : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]
theorem rimW_inj : Function.Injective rimW := by decide
theorem rimV_inj : Function.Injective rimV := by decide
theorem rimW_cyc : S0xCycUD s0x_S24 rimW {5, 6, 7} {0, 1, 2, 3, 4, 8} := by decide +kernel
theorem rimV_cyc : S0xCycUD s0x_S24 rimV {5, 6, 7, 8} {0, 1, 2, 3, 4} := by decide +kernel

example : pairsRU 5 [(0, 1), (1, 2), (4, 3)] = true := by decide
example : pairsRU 5 [(0, 1), (3, 2), (4, 3)] = true := by decide
example : pairsRU 6 [(0, 1), (1, 2), (4, 3), (5, 4)] = true := by decide
example : pairsRU 6 [(0, 1), (1, 2), (2, 3), (5, 4)] = true := by decide
example : pairsRU 6 [(0, 1), (3, 2), (4, 3), (5, 4)] = true := by decide

theorem llb {v w : Fin 7} {b d e : ℝ³} (x : Fin 7 → ℝ³)
    (h : ⟪x v - x 0, b⟫ < ⟪x w - x 0, b⟫) : LL x b d e v w :=
  ll_of_lt (by simp only [inner_sub_left] at h; linarith)

/-- facets 0..4,6,7 at (N, E, M) (common to both rims), `n5.N >= 0`. -/
theorem fac_NEM_5 (F : S0xFac 9 s0x_S24 x) (h5 : 0 ≤ ⟪F.N 5, x 5 - x 0⟫) :
    LexPos3 ⟪F.N 5, x 5 - x 0⟫ ⟪F.N 5, x 2 - x 0⟫ ⟪F.N 5, x 4 - x 0⟫ := by
  rcases h5.lt_or_eq with h | h
  · exact lp_pos h
  · refine lp_tie h.symm ?_
    rw [F.inner_sub, F.zero 5 2 (by decide)]; linarith [F.neg 5 0 (by decide)]

theorem fac_NEM_dn (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (ht : t ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9))) :
    LexPos3 (-⟪F.N t, x 5 - x 0⟫) (-⟪F.N t, x 2 - x 0⟫) (-⟪F.N t, x 4 - x 0⟫) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact lp_neg (f5_n0 F)
  · exact lp_neg (f5_n1 F)
  · refine lp_tie2 (by rw [f5_n2 F, neg_zero]) ?_ (neg_pos.2 (f4_n2 F))
    rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  · exact lp_tie (by rw [f5_n3 F, neg_zero]) (neg_pos.2 (C2Up025.e_n3 F))
  · exact lp_neg (f5_n4 F)

theorem sector125_closer (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hs : 1 < s)
    (h5 : 0 ≤ ⟪F.N 5, x 5 - x 0⟫) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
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
    by_cases h8 : t' = 8
    · subst h8; exact lp_neg ((n8_F5_sign F hx3 ht).1 hs)
    · exact fac_NEM_dn F t' (by revert ht' h8; revert t'; decide)

theorem sector125346_closer (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hs : s ≤ 1)
    (h8E : s = 1 → 0 ≤ ⟪F.N 8, x 2 - x 0⟫)
    (h5 : 0 ≤ ⟪F.N 5, x 5 - x 0⟫) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (prs : List (ℕ × ℕ)) (h : ∀ p ∈ prs, LL x (x 5 - x 0) (x 2 - x 0) (x 4 - x 0)
      (rimV (p.1 : ℕ)) (rimV (p.2 : ℕ))) (hok : pairsRU 6 prs = true) : Gen.LexAny F := by
  refine gen_closer F rimV (by norm_num) rimV_inj _ _ rimV_cyc (x 5 - x 0) (x 2 - x 0) (x 4 - x 0) ?_ ?_
    prs h hok
  · intro t' ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl
    · exact fac_NEM_5 F h5
    · exact lp_pos (f5_n6 F)
    · exact lp_pos h7
    · obtain ⟨-, h2, h3⟩ := n8_F5_sign F hx3 ht
      rcases hs.lt_or_eq with h' | h'
      · exact lp_pos (h2 h')
      · rcases (h8E h').lt_or_eq with h'' | h''
        · exact lp_tie (h3 h') h''
        · exact lp_tie2 (h3 h') h''.symm (n8_F4_pos F)
  · intro t' ht'
    exact fac_NEM_dn F t' ht'


theorem b3_gt_min {s t b3 b4 b5 : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t) (h3 : b3 = s * b4 + t * b5)
    (h4 : 0 < b4) (h5 : 0 < b5) (h34 : b3 ≤ b4) (h35 : b3 ≤ b5) : False := by
  nlinarith [mul_le_mul_of_nonneg_left h34 hs.le, mul_le_mul_of_nonneg_left h35 ht.le,
    mul_pos hs h4, mul_pos ht h5]

/-- **(22)** `d <= 1`, `s > 1`, `b3 > b6`  ==>  `Open38` (rim 12536, tilts (N, E, M), up {5,6,7}).
Hypotheses: `n5.N >= 0` (`d <= 1`), `b1 < b2` (`Z2 > 0`), `b6 < b3` (`w Z2 > F`, (21)). -/
theorem d1_gt_open38 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hs : 1 < s)
    (h5 : 0 ≤ ⟪F.N 5, x 5 - x 0⟫) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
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
  · refine sector125_closer F hx3 ht hs h5 h7 [(0, 1), (1, 2), (4, 3)] ?_ (by decide)
    intro pr hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl
    · simp only [c0, c1]; exact llb x hb12
    · simp only [c1, c2]; exact llb x hd
    · simp only [c4, c3]; exact llb x hb63
  · refine sector125_closer F hx3 ht hs h5 h7 [(0, 1), (3, 2), (4, 3)] ?_ (by decide)
    intro pr hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl
    · simp only [c0, c1]; exact llb x hb12
    · simp only [c3, c2]; exact llb x hd
    · simp only [c4, c3]; exact llb x hb63

/-- **(22')** `d <= 1`, `s <= 1`, `b4 > b6`  ==>  `Open38` (rim 125346, up {5,6,7,8}).
Hypotheses: `F >= 0` (`0 <= b1`), `b1 < b2`, `b1 <= b6`, `b6 < b4`, `n5.N >= 0`, and `n8.E >= 0` at `s = 1`. -/
theorem d1_le_open38 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs0 : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hs : s ≤ 1) (h8E : s = 1 → 0 ≤ ⟪F.N 8, x 2 - x 0⟫)
    (h5 : 0 ≤ ⟪F.N 5, x 5 - x 0⟫) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (hb1 : 0 ≤ ⟪x 1 - x 0, x 5 - x 0⟫) (hb12 : ⟪x 1 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫)
    (hb16 : ⟪x 1 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫)
    (hb64 : ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 4 - x 0, x 5 - x 0⟫) (hnl : ¬ Gen.LexAny F) : Open38 x := by
  have c0 : rimV ((0 : ℕ) : ZMod 6) = 1 := by decide
  have c1 : rimV ((1 : ℕ) : ZMod 6) = 2 := by decide
  have c2 : rimV ((2 : ℕ) : ZMod 6) = 5 := by decide
  have c3 : rimV ((3 : ℕ) : ZMod 6) = 3 := by decide
  have c4 : rimV ((4 : ℕ) : ZMod 6) = 4 := by decide
  have c5 : rimV ((5 : ℕ) : ZMod 6) = 6 := by decide
  have h3 := b3_eq hx3
  have h55 := inner_F5_pos F
  have h4pos : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by linarith
  by_contra hO
  have hd : ⟪x 2 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ ∨
      ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    by_contra hh; push Not at hh
    exact hO (open38_of hh.1 hh.2)
  apply hnl
  have hmin := fun h34 h35 => b3_gt_min hs0 ht hst h3 h4pos h55 h34 h35
  by_cases hA : ⟪x 2 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫
  · by_cases h43 : ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫
    · refine sector125346_closer F hx3 ht hs h8E h5 h7 [(0, 1), (1, 2), (4, 3), (5, 4)] ?_ (by decide)
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl
      · simp only [c0, c1]; exact llb x hb12
      · simp only [c1, c2]; exact llb x hA
      · simp only [c4, c3]; exact llb x h43
      · simp only [c5, c4]; exact llb x hb64
    · push Not at h43
      have h53 : ⟪x 5 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫ := by
        by_contra hh; push Not at hh; exact hmin h43 hh
      refine sector125346_closer F hx3 ht hs h8E h5 h7 [(0, 1), (1, 2), (2, 3), (5, 4)] ?_ (by decide)
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl
      · simp only [c0, c1]; exact llb x hb12
      · simp only [c1, c2]; exact llb x hA
      · simp only [c2, c3]; exact llb x h53
      · simp only [c5, c4]; exact llb x hb64
  · have hB : ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ := hd.resolve_left hA
    have h43 : ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫ := by
      by_contra hh; push Not at hh; exact hmin hh hB.le
    refine sector125346_closer F hx3 ht hs h8E h5 h7 [(0, 1), (3, 2), (4, 3), (5, 4)] ?_ (by decide)
    intro pr hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl | rfl
    · simp only [c0, c1]; exact llb x hb12
    · simp only [c3, c2]; exact llb x hB
    · simp only [c4, c3]; exact llb x h43
    · simp only [c5, c4]; exact llb x hb64


/-! ## 4. ResS1 reduction (s = 1, d > 1) -/

example : pairsRU 5 [(1, 2), (2, 3), (0, 4)] = true := by decide
example : pairsRU 5 [(1, 2), (4, 3), (0, 4)] = true := by decide
example : pairsRU 5 [(0, 1), (3, 2), (4, 3)] = true := by decide
example : pairsRU 5 [(2, 1), (3, 2), (4, 3)] = true := by decide

theorem llb0 {w : Fin 7} {b d e : ℝ³} (x : Fin 7 → ℝ³) (h : 0 < ⟪x w - x 0, b⟫) : LL x b d e 0 w :=
  ll_of_lt (by simp only [inner_sub_left] at h; linarith)

/-- tie at the leading view resolved by the tilts: `⟪x w - x v, b⟫ = 0`, then `d` or `e`. -/
theorem ll_tie {v w : Fin 7} {b d e : ℝ³} (x : Fin 7 → ℝ³) (h0 : ⟪x w - x v, b⟫ = 0)
    (h : 0 < ⟪x w - x v, d⟫ ∨ (⟪x w - x v, d⟫ = 0 ∧ 0 < ⟪x w - x v, e⟫)) : LL x b d e v w := by
  simp only [inner_sub_left] at h0 h
  refine Or.inr ⟨by simp only; linarith, ?_⟩
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl (by simp only; linarith)
  · exact Or.inr ⟨by simp only; linarith, by simp only; linarith⟩

theorem s1_B_pure {t b2 b3 b4 b5 b6 : ℝ} (ht : 0 < t) (hb2 : 0 < b2) (hb5 : 0 < b5) (h3 : b3 = b4 + t * b5)
    (hB : ¬ RobUni (fun i : ZMod 5 => ![0, b2, b6, b3, b4] i)) : b6 ≤ b3 ∧ b6 ≤ b2 := by
  by_contra hn
  apply hB
  have hd : b3 < b6 ∨ b2 < b6 := by
    by_contra hh; push Not at hh; exact hn ⟨hh.1, hh.2⟩
  have := mul_pos ht hb5
  apply ru5_of
  rcases hd with hd | hd <;> rcases lt_or_ge b4 0 with h4 | h4 <;>
    (repeat' apply And.intro) <;> (rintro ⟨e1, e2, e3, e4⟩; linarith)

theorem s1_A_pure {t b2 b3 b4 b5 b6 : ℝ} (ht : 0 < t) (hb5 : 0 < b5) (h3 : b3 = b4 + t * b5) (h64 : b6 < b4)
    (hd : b2 < b5 ∨ b3 < b5) : RobUni (fun i : ZMod 5 => ![b2, b5, b3, b4, b6] i) := by
  have := mul_pos ht hb5
  apply ru5_of
  rcases hd with hd | hd <;>
    (repeat' apply And.intro) <;> (rintro ⟨e1, e2, e3, e4⟩; linarith)

theorem sectorN_closer (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hs : s ≤ 1)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (prs : List (ℕ × ℕ)) (h : ∀ p ∈ prs, LL x (x 5 - x 0) (x 4 - x 0) (-(x 2 - x 0))
      (rimN (p.1 : ℕ)) (rimN (p.2 : ℕ))) (hok : pairsRU 5 prs = true) : Gen.LexAny F := by
  refine gen_closer F rimN (by norm_num) rimN_inj _ _ rimN_cyc (x 5 - x 0) (x 4 - x 0)
    (-(x 2 - x 0)) ?_ ?_ prs h hok
  · intro t' ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl
    · exact lp_tie2 (f5_n3 F) (f4_n3 F) (by rw [inner_neg_right]; linarith [C2Up025.e_n3 F])
    · exact lp_pos (f5_n6 F)
    · exact lp_pos h7
    · obtain ⟨-, h2, h3⟩ := n8_F5_sign F hx3 ht
      rcases hs.lt_or_eq with h' | h'
      · exact lp_pos (h2 h')
      · exact lp_tie (h3 h') (n8_F4_pos F)
  · intro t' ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg (f5_n0 F)
    · exact lp_neg (f5_n1 F)
    · exact Or.inr ⟨by rw [f5_n2 F, neg_zero], Or.inl (neg_pos.2 (f4_n2 F))⟩
    · exact lp_neg (f5_n4 F)
    · exact lp_neg h5

theorem sectorA'_closer (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hs : s ≤ 1)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (prs : List (ℕ × ℕ)) (h : ∀ p ∈ prs, LL x (x 5 - x 0) (x 4 - x 0) (x 2 - x 0)
      (mmLong (p.1 : ℕ)) (mmLong (p.2 : ℕ))) (hok : pairsRU 5 prs = true) : Gen.LexAny F := by
  refine gen_closer F mmLong (by norm_num) mmLong_inj _ _ mmLong_cyc (x 5 - x 0) (x 4 - x 0) (x 2 - x 0)
    ?_ ?_ prs h hok
  · intro t' ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl
    · exact lp_pos (f5_n6 F)
    · exact lp_pos h7
    · exact n8_lexUp F hx3 ht hs
  · intro t' ht'
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
    rcases ht' with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by rw [f5_n2 F, neg_zero], Or.inl (neg_pos.2 (f4_n2 F))⟩
    · exact Or.inr ⟨by rw [f5_n3 F, neg_zero], Or.inr ⟨by rw [f4_n3 F, neg_zero],
        neg_pos.2 (C2Up025.e_n3 F)⟩⟩
    · exact lp_neg (f5_n4 F)
    · exact lp_neg h5

/-- (11): `b4 < b6 = b2`, `b5 >= b2`, `b3 >= b6`. -/
def P11 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 6 - x 0, x 5 - x 0⟫ ∧ ⟪x 6 - x 0, x 5 - x 0⟫ = ⟪x 2 - x 0, x 5 - x 0⟫ ∧
  ⟪x 2 - x 0, x 5 - x 0⟫ ≤ ⟪x 5 - x 0, x 5 - x 0⟫ ∧ ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 3 - x 0, x 5 - x 0⟫

/-- (8): `h < 0` (`h = D.M`, `D = x4 - x6`), `b4 = b6 = b2`, `b5 >= b2`. -/
def P8 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 4 - x 6, x 4 - x 0⟫ < 0 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 6 - x 0, x 5 - x 0⟫ ∧
  ⟪x 6 - x 0, x 5 - x 0⟫ = ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 2 - x 0, x 5 - x 0⟫ ≤ ⟪x 5 - x 0, x 5 - x 0⟫

/-- the unresolved tie `b4 = b6`, `h = 0`, `k <= 0` (`k = D.E`), before the D-view argument that
leaves (9). -/
def P9h (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 4 - x 0, x 5 - x 0⟫ = ⟪x 6 - x 0, x 5 - x 0⟫ ∧ ⟪x 4 - x 6, x 4 - x 0⟫ = 0 ∧
  ⟪x 4 - x 6, x 2 - x 0⟫ ≤ 0

theorem resS1_reduce (F : S0xFac 9 s0x_S24 x) {t : ℝ}
    (hx3 : x 3 - x 0 = (1 : ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (h7 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (hb2 : 0 < ⟪x 2 - x 0, x 5 - x 0⟫) (hnl : ¬ Gen.LexAny F) :
    Open38 x ∨ P11 x ∨ P8 x ∨ P9h x := by
  have hb5 := inner_F5_pos F
  have h3 : ⟪x 3 - x 0, x 5 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    have := b3_eq hx3; linarith
  -- (10)
  obtain ⟨h63, h62⟩ := s1_B_pure ht hb2 hb5 h3 (fun h => hnl (f5_sectorB_lexAny F h5 h7
    (n8_lexDown F hx3 ht le_rfl) h))
  have c0 : rimN ((0 : ℕ) : ZMod 5) = 0 := by decide
  have c1 : rimN ((1 : ℕ) : ZMod 5) = 4 := by decide
  have c2 : rimN ((2 : ℕ) : ZMod 5) = 6 := by decide
  have c3 : rimN ((3 : ℕ) : ZMod 5) = 2 := by decide
  have c4 : rimN ((4 : ℕ) : ZMod 5) = 5 := by decide
  have d0 : mmLong ((0 : ℕ) : ZMod 5) = 2 := by decide
  have d1 : mmLong ((1 : ℕ) : ZMod 5) = 5 := by decide
  have d2 : mmLong ((2 : ℕ) : ZMod 5) = 3 := by decide
  have d3 : mmLong ((3 : ℕ) : ZMod 5) = 4 := by decide
  have d4 : mmLong ((4 : ℕ) : ZMod 5) = 6 := by decide
  -- A'-type closure given 6 below 4 (as an `LL`)
  have hA' : LL x (x 5 - x 0) (x 4 - x 0) (x 2 - x 0) 6 4 → Open38 x := by
    intro l64
    by_contra hO
    have hd : ⟪x 2 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ ∨
        ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ := by
      by_contra hh; push Not at hh
      exact hO (open38_of hh.1 hh.2)
    have l43 : LL x (x 5 - x 0) (x 4 - x 0) (x 2 - x 0) 4 3 := llb x (by rw [h3]; nlinarith)
    apply hnl
    rcases hd with hd | hd
    · refine sectorA'_closer F hx3 ht le_rfl h5 h7 [(0, 1), (3, 2), (4, 3)] ?_ (by decide)
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      · simp only [d0, d1]; exact llb x hd
      · simp only [d3, d2]; exact l43
      · simp only [d4, d3]; exact l64
    · refine sectorA'_closer F hx3 ht le_rfl h5 h7 [(2, 1), (3, 2), (4, 3)] ?_ (by decide)
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      · simp only [d2, d1]; exact llb x hd
      · simp only [d3, d2]; exact l43
      · simp only [d4, d3]; exact l64
  -- (5)-type closure given 4 below 6 (as an `LL`)
  have h05 : LL x (x 5 - x 0) (x 4 - x 0) (-(x 2 - x 0)) 4 6 →
      (⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫ ∨ ⟪x 5 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫) →
      False := by
    intro l46 hc
    apply hnl
    rcases hc with hc | hc
    · refine sectorN_closer F hx3 ht le_rfl h5 h7 [(1, 2), (2, 3), (0, 4)] ?_ (by decide)
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      · simp only [c1, c2]; exact l46
      · simp only [c2, c3]; exact llb x hc
      · simp only [c0, c4]; exact llb0 x hb5
    · refine sectorN_closer F hx3 ht le_rfl h5 h7 [(1, 2), (4, 3), (0, 4)] ?_ (by decide)
      intro pr hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl
      · simp only [c1, c2]; exact l46
      · simp only [c4, c3]; exact llb x hc
      · simp only [c0, c4]; exact llb0 x hb5
  rcases lt_trichotomy ⟪x 4 - x 0, x 5 - x 0⟫ ⟪x 6 - x 0, x 5 - x 0⟫ with h46 | h46 | h46
  · -- b4 < b6
    by_cases hc : ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫ ∨
        ⟪x 5 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫
    · exact (h05 (llb x h46) hc).elim
    · push Not at hc
      right; left
      exact ⟨h46, le_antisymm h62 hc.1, hc.2, h63⟩
  · -- b4 = b6
    rcases lt_trichotomy ⟪x 4 - x 6, x 4 - x 0⟫ 0 with hh | hh | hh
    · by_cases hc : ⟪x 6 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫ ∨
          ⟪x 5 - x 0, x 5 - x 0⟫ < ⟪x 2 - x 0, x 5 - x 0⟫
      · refine (h05 (ll_tie x (by simp only [inner_sub_left] at h46 ⊢; linarith) (Or.inl ?_)) hc).elim
        simp only [inner_sub_left] at hh ⊢; linarith
      · push Not at hc
        right; right; left
        exact ⟨hh, h46, le_antisymm h62 hc.1, hc.2⟩
    · by_cases hk : 0 < ⟪x 4 - x 6, x 2 - x 0⟫
      · left
        refine hA' (ll_tie x (by simp only [inner_sub_left] at h46 ⊢; linarith) (Or.inr ⟨?_, ?_⟩))
        · simp only [inner_sub_left] at hh ⊢; linarith
        · simp only [inner_sub_left] at hk ⊢; linarith
      · right; right; right
        exact ⟨h46, hh, not_lt.1 hk⟩
    · left
      exact hA' (ll_tie x (by simp only [inner_sub_left] at h46 ⊢; linarith) (Or.inl (by
        simp only [inner_sub_left] at hh ⊢; linarith)))
  · -- b6 < b4
    left
    by_contra hO
    have hd : ⟪x 2 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ ∨
        ⟪x 3 - x 0, x 5 - x 0⟫ < ⟪x 5 - x 0, x 5 - x 0⟫ := by
      by_contra hh; push Not at hh
      exact hO (open38_of hh.1 hh.2)
    exact hnl (f5_sectorA'_lexAny F h5 h7 (n8_lexUp F hx3 ht le_rfl)
      (s1_A_pure ht hb5 h3 h46 hd))

end Minimality.B17Red
