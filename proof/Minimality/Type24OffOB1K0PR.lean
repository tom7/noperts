module

public import Minimality.Type24OffOB1K0VBC

/-!
# Type24OffOB1K0PR

Right-angle chord-64 residue of ResK0K: the edge views P = lex(x1 - x6, N3, N0) (Carbon A125 item 3; P EDGE-VIEW DERIVATION and P GAPS in nopert229 notes/RISK-OFFOB1-1201.md) and R = E1:206:-++.  lexAny_of_P_D1: P closes on the facet cell f2, f3, f6 (x6 below x1) under the dispatch test D1 = (G02 > 0 or G12 > 0) and (G12 < 0 or z2 > z3) (rim minimum derived; 3 rim cases).  lexAny_of_R (cases R_I rim 0,1,6,3,5 and R_II rim 0,1,6,4): G01 > 0, G12 < 0 strict, omega4 > 0, f8 x1 != f8 x2, and the open lemma I6 as hypothesis hac (f8 x2 < f8 x1 -> f3 x2 < f3 x1; expected from B1 by a Cramer identity, never failed on samples).  Satisfiable on 1382 / 116 of 2558 sampled points.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

theorem pr_comp (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (k : Fin 9) (y : ℝ³) :
    ⟪F.N k, y⟫ = (⟪y, x 0 - x 4⟫ / vmA x) * (F.f k (x 0) - F.f k (x 4)) +
      (⟪y, x 3 - x 4⟫ / vmB x) * (F.f k (x 3) - F.f k (x 4)) +
      (⟪y, x 6 - x 4⟫ / vmC x) * (F.f k (x 6) - F.f k (x 4)) := by
  have e := congrArg (fun w => ⟪F.N k, w⟫) (vm_span F hc hRA hdec y)
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at e
  exact e

theorem pr_pos (r u v : ℝ) (hu : u < 0) (hv : v < 0) (h : u = r * v) : 0 < r := by
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg (neg_nonneg.2 hn) (neg_nonneg.2 hv.le)]

theorem pr_neg (r u v : ℝ) (hu : 0 < u) (hv : v < 0) (h : u = r * v) : r < 0 := by
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg hn (neg_nonneg.2 hv.le)]

/-- Component along `e_A` of a vector, sign from facet 8 (`{3,4,6}`). -/
theorem pr_A8 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (y : ℝ³) : ⟪F.N 8, y⟫ = (⟪y, x 0 - x 4⟫ / vmA x) * F.f 8 (x 0) := by
  have e := pr_comp F hc hRA hdec 8 y
  rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e
  rw [e]; ring

theorem pr_B4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (y : ℝ³) : ⟪F.N 4, y⟫ = (⟪y, x 3 - x 4⟫ / vmB x) * F.f 4 (x 3) := by
  have e := pr_comp F hc hRA hdec 4 y
  rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at e
  rw [e]; ring

theorem pr_C3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (y : ℝ³) : ⟪F.N 3, y⟫ = (⟪y, x 6 - x 4⟫ / vmC x) * F.f 3 (x 6) := by
  have e := pr_comp F hc hRA hdec 3 y
  rw [F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)] at e
  rw [e]; ring

theorem pr_div_pos {a b : ℝ} (hb : 0 < b) (h : 0 < a / b) : 0 < a := by
  have := mul_pos h hb; rwa [div_mul_cancel₀ _ hb.ne'] at this

theorem pr_div_neg {a b : ℝ} (hb : 0 < b) (h : a / b < 0) : a < 0 := by
  by_contra hn; push Not at hn
  exact absurd h (not_lt.2 (div_nonneg hn hb.le))

/-! ### P -/

theorem pr_N3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (k : Fin 9) (h6 : F.f k (x 6) = 0) (h4 : F.f k (x 4) < 0) : ⟪F.N k, F.N 3⟫ < 0 := by
  obtain ⟨-, -, hC⟩ := vm_ABC_pos F
  have e := pr_comp F hc hRA hdec k (F.N 3)
  rw [F.inner_sub 3 0 4, F.inner_sub 3 3 4, F.inner_sub 3 6 4, F.zero 3 0 (by decide),
    F.zero 3 3 (by decide), F.zero 3 4 (by decide)] at e
  have f36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have e2 : ⟪F.N k, F.N 3⟫ = (F.f 3 (x 6) / vmC x) * (-(F.f k (x 4))) := by rw [e, h6]; ring
  rw [e2]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos f36 hC) (by linarith)

theorem pr_a1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < ⟪x 1 - x 4, x 0 - x 4⟫ := by
  obtain ⟨hA, -, -⟩ := vm_ABC_pos F
  have e := pr_A8 F hc hRA hdec (x 1 - x 4)
  rw [F.inner_sub, F.zero 8 4 (by decide), sub_zero] at e
  exact pr_div_pos hA (pr_pos _ _ _ (F.neg 8 1 (by decide)) (F.neg 8 0 (by decide)) e)

theorem pr_b1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < ⟪x 1 - x 4, x 3 - x 4⟫ := by
  obtain ⟨-, hB, -⟩ := vm_ABC_pos F
  have e := pr_B4 F hc hRA hdec (x 1 - x 4)
  rw [F.inner_sub, F.zero 4 4 (by decide), sub_zero] at e
  exact pr_div_pos hB (pr_pos _ _ _ (F.neg 4 1 (by decide)) (F.neg 4 3 (by decide)) e)

theorem pr_zA (hc : K0Ch64 x) {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 0, x 1 - x 6⟫ - ⟪x 4, x 1 - x 6⟫ = ⟪x 1 - x 4, x 0 - x 4⟫ := by
  rw [← inner_sub_left]
  have h : x 1 - x 6 = (x 1 - x 4) - (x 6 - x 4) := by abel
  have o := (vm_orth hc hdec).1
  have c1 := real_inner_comm (x 6 - x 4) (x 0 - x 4)
  have c2 := real_inner_comm (x 1 - x 4) (x 0 - x 4)
  rw [h, inner_sub_right]; linarith

theorem pr_zB (hc : K0Ch64 x) {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 3, x 1 - x 6⟫ - ⟪x 4, x 1 - x 6⟫ = ⟪x 1 - x 4, x 3 - x 4⟫ := by
  rw [← inner_sub_left]
  have h : x 1 - x 6 = (x 1 - x 4) - (x 6 - x 4) := by abel
  have o := (vm_orth hc hdec).2
  have c1 := real_inner_comm (x 6 - x 4) (x 3 - x 4)
  have c2 := real_inner_comm (x 1 - x 4) (x 3 - x 4)
  rw [h, inner_sub_right]; linarith

theorem pr_z10 :
    ⟪x 1, x 1 - x 6⟫ - ⟪x 0, x 1 - x 6⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := by
  rw [← inner_sub_left]
  have h1 : x 0 - x 1 = -(x 1 - x 0) := by abel
  have h2 : x 6 - x 1 = -(x 1 - x 6) := by abel
  rw [h1, h2, inner_neg_neg]

theorem pr_z12 :
    ⟪x 1, x 1 - x 6⟫ - ⟪x 2, x 1 - x 6⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := by
  rw [← inner_sub_left]
  have h1 : x 2 - x 1 = -(x 1 - x 2) := by abel
  have h2 : x 6 - x 1 = -(x 1 - x 6) := by abel
  rw [h1, h2, inner_neg_neg]

def prL : Fin 3 → Lev := ![.pair 1 6, .nrm 3 true, .nrm 0 true]
def prRim : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

theorem pr_P_gen (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h2 : F.f 2 (x 6) < F.f 2 (x 1)) (h3 : F.f 3 (x 6) < F.f 3 (x 1)) (h6 : F.f 6 (x 6) < F.f 6 (x 1))
    (rf : List (List RimAtom)) (hrf : RimFacts F prL (fun _ => 0) rf)
    (hok : rimOK prL prRim rf [] = true) : Gen.LexAny F := by
  have n1 := pr_N3 F hc hRA hdec 1 (F.zero 1 6 (by decide)) (F.neg 1 4 (by decide))
  have n5 := pr_N3 F hc hRA hdec 5 (F.zero 5 6 (by decide)) (F.neg 5 4 (by decide))
  refine lexAny_of_view F prL (fun _ => 0) prRim ({0, 2, 3, 6} : Finset (Fin 9))
    ({1, 4, 5, 7, 8} : Finset (Fin 9))
    [(2, 0, .pos), (3, 0, .pos), (6, 0, .pos), (1, 1, .neg), (5, 1, .neg)]
    ⟨?_, ?_, ?_, n1, n5⟩ rf hrf [] trivial [] trivial ?_
  · show 0 < ⟪F.N 2, x 1 - x 6⟫; rw [F.inner_sub]; linarith
  · show 0 < ⟪F.N 3, x 1 - x 6⟫; rw [F.inner_sub]; linarith
  · show 0 < ⟪F.N 6, x 1 - x 6⟫; rw [F.inner_sub]; linarith
  · rw [viewOK, Bool.and_eq_true]; exact ⟨by decide, hok⟩

theorem lexAny_of_P_D1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h2 : F.f 2 (x 6) < F.f 2 (x 1)) (h3 : F.f 3 (x 6) < F.f 3 (x 1)) (h6 : F.f 6 (x 6) < F.f 6 (x 1))
    (hD1a : 0 < ⟪x 0 - x 1, x 6 - x 1⟫ ∨ 0 < ⟪x 2 - x 1, x 6 - x 1⟫)
    (hD1b : ⟪x 2 - x 1, x 6 - x 1⟫ < 0 ∨ ⟪x 3, x 1 - x 6⟫ < ⟪x 2, x 1 - x 6⟫) :
    Gen.LexAny F := by
  have a1 := pr_a1 F hc hRA hdec
  have b1 := pr_b1 F hc hRA hdec
  have zA := pr_zA hc hdec
  have zB := pr_zB hc hdec
  have z10 := pr_z10 (x := x)
  have z12 := pr_z12 (x := x)
  have m0 : ⟪x 4, x 1 - x 6⟫ < ⟪x 0, x 1 - x 6⟫ := by linarith
  have m3 : ⟪x 4, x 1 - x 6⟫ < ⟪x 3, x 1 - x 6⟫ := by linarith
  have gen := pr_P_gen F hc hRA hdec h2 h3 h6
  by_cases hG : ⟪x 2 - x 1, x 6 - x 1⟫ < 0
  · have hG02 : 0 < ⟪x 0 - x 1, x 6 - x 1⟫ := by
      rcases hD1a with h | h
      · exact h
      · linarith
    refine gen [[(4, 0, 0, .neg)], [(4, 1, 0, .neg)], [(4, 2, 0, .neg)], [(4, 3, 0, .neg)],
      [(1, 0, 0, .pos)], [(1, 2, 0, .neg)]] ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (by decide)
    · exact m0
    · show ⟪x 4, x 1 - x 6⟫ < ⟪x 1, x 1 - x 6⟫; linarith
    · show ⟪x 4, x 1 - x 6⟫ < ⟪x 2, x 1 - x 6⟫; linarith
    · exact m3
    · show ⟪x 0, x 1 - x 6⟫ < ⟪x 1, x 1 - x 6⟫; linarith
    · show ⟪x 1, x 1 - x 6⟫ < ⟪x 2, x 1 - x 6⟫; linarith
  · push Not at hG
    have h23 : ⟪x 3, x 1 - x 6⟫ < ⟪x 2, x 1 - x 6⟫ := by
      rcases hD1b with h | h
      · linarith
      · exact h
    by_cases hG' : 0 < ⟪x 2 - x 1, x 6 - x 1⟫
    · refine gen [[(4, 0, 0, .neg)], [(4, 1, 0, .neg)], [(4, 2, 0, .neg)], [(4, 3, 0, .neg)],
        [(1, 2, 0, .pos)], [(2, 3, 0, .pos)]] ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (by decide)
      · exact m0
      · show ⟪x 4, x 1 - x 6⟫ < ⟪x 1, x 1 - x 6⟫; linarith
      · show ⟪x 4, x 1 - x 6⟫ < ⟪x 2, x 1 - x 6⟫; linarith
      · exact m3
      · show ⟪x 2, x 1 - x 6⟫ < ⟪x 1, x 1 - x 6⟫; linarith
      · exact h23
    · have hG02 : 0 < ⟪x 0 - x 1, x 6 - x 1⟫ := by
        rcases hD1a with h | h
        · exact h
        · linarith
      refine gen [[(4, 0, 0, .neg)], [(4, 1, 0, .neg)], [(4, 2, 0, .neg)], [(4, 3, 0, .neg)],
        [(1, 0, 0, .pos)], [(2, 3, 0, .pos)]] ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ (by decide)
      · exact m0
      · show ⟪x 4, x 1 - x 6⟫ < ⟪x 1, x 1 - x 6⟫; linarith
      · show ⟪x 4, x 1 - x 6⟫ < ⟪x 2, x 1 - x 6⟫; linarith
      · exact m3
      · show ⟪x 0, x 1 - x 6⟫ < ⟪x 1, x 1 - x 6⟫; linarith
      · exact h23

/-! ### R = E1:206:-++ -/

def prLR : Fin 3 → Lev := ![.pair 1 2, .pair 0 1, .pair 6 1]
def prRimI : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
def prRimII : ZMod 4 → Fin 7 := ![0, 1, 6, 4]

theorem rz_01 : ⟪x 1, x 1 - x 2⟫ - ⟪x 0, x 1 - x 2⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := by
  rw [← inner_sub_left]
  have h1 : x 0 - x 1 = -(x 1 - x 0) := by abel
  have h2 : x 2 - x 1 = -(x 1 - x 2) := by abel
  rw [h1, h2, inner_neg_neg]

theorem rz_16 : ⟪x 6, x 1 - x 2⟫ - ⟪x 1, x 1 - x 2⟫ = -⟪x 2 - x 1, x 6 - x 1⟫ := by
  rw [← inner_sub_left]
  have h2 : x 2 - x 1 = -(x 1 - x 2) := by abel
  rw [h2, inner_neg_left, real_inner_comm, neg_neg]

theorem rz_alg (Z0 Z3 Z4 Z5 s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hrel : Z3 - Z0 = s * (Z4 - Z0) + t * (Z5 - Z0)) (h0 : Z0 < Z4) (h3 : Z3 < Z4) :
    Z5 < Z3 ∨ Z5 < Z0 := by
  by_contra hn
  push Not at hn
  obtain ⟨n3, n0⟩ := hn
  rcases le_or_gt t 1 with h1 | h1
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3.le), mul_pos (sub_pos.2 hst) (sub_pos.2 h0),
      mul_le_mul_of_nonneg_left n3 ht.le]
  · nlinarith [mul_nonneg (sub_pos.2 h1).le (sub_nonneg.2 (show (1 - s) * (Z0 - Z4) ≤ Z3 - Z4 by
        nlinarith [mul_le_mul_of_nonneg_left n0 ht.le])), mul_pos hs ht, mul_pos (mul_pos hs ht) (sub_pos.2 h0),
      mul_le_mul_of_nonneg_left n3 ht.le]

theorem lexAny_of_R_II (F : S0xFac 9 s0x_S24 x)
    (hG01 : 0 < ⟪x 0 - x 1, x 2 - x 1⟫) (hG12 : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hDa : F.f 8 (x 1) < F.f 8 (x 2)) (hDb : F.f 4 (x 2) < F.f 4 (x 1))
    (hDc : F.f 3 (x 1) < F.f 3 (x 2)) : Gen.LexAny F := by
  have z01 := rz_01 (x := x)
  have z16 := rz_16 (x := x)
  refine lexAny_of_view F prLR (fun _ => 0) prRimII ({1, 4} : Finset (Fin 9))
    ({0, 2, 3, 5, 6, 7, 8} : Finset (Fin 9))
    [(3, 0, .neg), (4, 0, .pos), (8, 0, .neg)]
    ⟨?_, ?_, ?_⟩ [[(0, 1, 0, .neg)], [(1, 6, 0, .neg)]] ⟨?_, ?_⟩ [] trivial [] trivial (by decide)
  · show ⟪F.N 3, x 1 - x 2⟫ < 0; rw [F.inner_sub]; linarith
  · show 0 < ⟪F.N 4, x 1 - x 2⟫; rw [F.inner_sub]; linarith
  · show ⟪F.N 8, x 1 - x 2⟫ < 0; rw [F.inner_sub]; linarith
  · show ⟪x 0, x 1 - x 2⟫ < ⟪x 1, x 1 - x 2⟫; linarith
  · show ⟪x 1, x 1 - x 2⟫ < ⟪x 6, x 1 - x 2⟫; linarith

theorem lexAny_of_R_I (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hG01 : 0 < ⟪x 0 - x 1, x 2 - x 1⟫) (hG12 : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hDa : F.f 8 (x 2) < F.f 8 (x 1)) (hDb : F.f 4 (x 2) < F.f 4 (x 1))
    (hDc : F.f 3 (x 2) < F.f 3 (x 1)) : Gen.LexAny F := by
  obtain ⟨hA, hB, -⟩ := vm_ABC_pos F
  have z01 := rz_01 (x := x)
  have z16 := rz_16 (x := x)
  have eA := pr_A8 F hc hRA hdec (x 1 - x 2)
  have eB := pr_B4 F hc hRA hdec (x 1 - x 2)
  rw [F.inner_sub] at eA eB
  have kA : ⟪x 1 - x 2, x 0 - x 4⟫ < 0 := pr_div_neg hA (pr_neg _ _ _ (by linarith) (F.neg 8 0 (by decide)) eA)
  have kB : ⟪x 1 - x 2, x 3 - x 4⟫ < 0 := pr_div_neg hB (pr_neg _ _ _ (by linarith) (F.neg 4 3 (by decide)) eB)
  have c0 : ⟪x 0, x 1 - x 2⟫ - ⟪x 4, x 1 - x 2⟫ = ⟪x 1 - x 2, x 0 - x 4⟫ := by
    rw [← inner_sub_left, real_inner_comm]
  have c3 : ⟪x 3, x 1 - x 2⟫ - ⟪x 4, x 1 - x 2⟫ = ⟪x 1 - x 2, x 3 - x 4⟫ := by
    rw [← inner_sub_left, real_inner_comm]
  have hrel : ⟪x 3, x 1 - x 2⟫ - ⟪x 0, x 1 - x 2⟫ = s * (⟪x 4, x 1 - x 2⟫ - ⟪x 0, x 1 - x 2⟫) +
      t * (⟪x 5, x 1 - x 2⟫ - ⟪x 0, x 1 - x 2⟫) := by
    have := congrArg (fun w => ⟪w, x 1 - x 2⟫) hdec
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at this
    exact this
  have key := rz_alg _ _ _ _ s t hs ht hst hrel (by linarith) (by linarith)
  refine lexAny_of_view F prLR (fun _ => 0) prRimI ({1, 3, 4, 8} : Finset (Fin 9))
    ({0, 2, 5, 6, 7} : Finset (Fin 9))
    [(3, 0, .pos), (4, 0, .pos), (8, 0, .pos)]
    ⟨?_, ?_, ?_⟩ [[(0, 1, 0, .neg)], [(1, 6, 0, .neg)], [(5, 3, 0, .neg), (5, 0, 0, .neg)]]
    ⟨?_, ?_, ?_⟩ [] trivial [] trivial (by decide)
  · show 0 < ⟪F.N 3, x 1 - x 2⟫; rw [F.inner_sub]; linarith
  · show 0 < ⟪F.N 4, x 1 - x 2⟫; rw [F.inner_sub]; linarith
  · show 0 < ⟪F.N 8, x 1 - x 2⟫; rw [F.inner_sub]; linarith
  · show ⟪x 0, x 1 - x 2⟫ < ⟪x 1, x 1 - x 2⟫; linarith
  · show ⟪x 1, x 1 - x 2⟫ < ⟪x 6, x 1 - x 2⟫; linarith
  · exact key

theorem rz_b (F : S0xFac 9 s0x_S24 x) (hw4 : 0 < omega4 x) : F.f 4 (x 2) < F.f 4 (x 1) := by
  have e := fac_eval F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
  have p1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have hb : oblX2 x 4 ≠ 0 := by
    intro h; rw [omega4, h, div_zero] at hw4; exact lt_irrefl _ hw4
  have h2 : F.f 4 (x 2) - F.f 4 (x 1) = F.f 4 (x 1) * omega4 x := by
    rw [omega4]; field_simp; linarith
  nlinarith [mul_pos_of_neg_of_neg p1 (neg_neg_of_pos hw4)]

theorem lexAny_of_R (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hG01 : 0 < ⟪x 0 - x 1, x 2 - x 1⟫) (hG12 : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hw4 : 0 < omega4 x) (hDa0 : F.f 8 (x 1) ≠ F.f 8 (x 2))
    (hac : F.f 8 (x 2) < F.f 8 (x 1) → F.f 3 (x 2) < F.f 3 (x 1)) : Gen.LexAny F := by
  have hDb := rz_b F hw4
  rcases lt_or_gt_of_ne hDa0 with h | h
  · obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
    have z01 := rz_01 (x := x)
    have z16 := rz_16 (x := x)
    have eA := pr_A8 F hc hRA hdec (x 1 - x 2)
    have eC := pr_C3 F hc hRA hdec (x 1 - x 2)
    rw [F.inner_sub] at eA eC
    have kA : 0 < ⟪x 1 - x 2, x 0 - x 4⟫ :=
      pr_div_pos hA (pr_pos _ _ _ (by linarith) (F.neg 8 0 (by decide)) eA)
    have c0 : ⟪x 0, x 1 - x 2⟫ - ⟪x 4, x 1 - x 2⟫ = ⟪x 1 - x 2, x 0 - x 4⟫ := by
      rw [← inner_sub_left, real_inner_comm]
    have c6 : ⟪x 6, x 1 - x 2⟫ - ⟪x 4, x 1 - x 2⟫ = ⟪x 1 - x 2, x 6 - x 4⟫ := by
      rw [← inner_sub_left, real_inner_comm]
    have kC : 0 < ⟪x 1 - x 2, x 6 - x 4⟫ := by linarith
    have f36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
    have : F.f 3 (x 1) - F.f 3 (x 2) < 0 := by
      rw [eC]; exact mul_neg_of_pos_of_neg (div_pos kC hC) f36
    exact lexAny_of_R_II F hG01 hG12 h hDb (by linarith)
  · exact lexAny_of_R_I F hc hRA hdec hs ht hst hG01 hG12 h hDb (hac h)

end Minimality.T24.OSpec
