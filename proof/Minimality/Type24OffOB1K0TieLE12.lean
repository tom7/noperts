module

public import MathlibSubset
public import Minimality.Type24OffOB1K0R4E36
public import Minimality.Type24OffOB1K0R4Split
public import Minimality.Type24OffOB1K0TieLetters

/-!
# Type24OffOB1K0TieLE12

Letter lexAny_of_e12w (view x2-x1, x2-x4, x0-x4, cycle 0 1 6 3 5) and lexAny_of_e54n (cycle 0 2 3 4), the d016 inequality k0tie_d016_neg, the tie facts k0R4_tie_core / k0R4_tie_V (VBC5 tie in branch V) / k0R4_Q2_tie_c (Q2 z2 tie with a1 <= 1, coordinate form), and k0R4_split_b2'' (k0R4_split_b2' without the tie hypothesis).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.LexCell Minimality.T24.ViewGen Minimality.T24.K0fc

namespace Minimality.T24.K0fc

variable {x : Fin 7 → ℝ³}

private theorem k0tie_d016_neg (A B C a1 b1 c1 b2 g : ℝ) (hA : 0 < A) (hB : 0 < B) (hg : 0 < g)
    (ha0 : 0 ≤ a1) (ha1 : a1 ≤ 1) (hb1 : 0 < b1)
    (hc1 : 0 < c1) (hbc : b1 + c1 < 1) (hW : 0 < c1 * b2 - b1 * g) (htie : C * g = B * b2) :
    -A * a1 * (1 - a1) + B * b1 ^ 2 - C * c1 * (1 - c1) < 0 := by
  have hb2 : 0 < b2 := by
    by_contra h; push Not at h
    linarith only [mul_nonneg hc1.le (neg_nonneg.2 h), mul_pos hb1 hg, hW, hc1, h, hb1, hg]
  have key : g * (-A * a1 * (1 - a1) + B * b1 ^ 2 - C * c1 * (1 - c1)) =
      -(g * A * a1 * (1 - a1)) - B * (b1 * (c1 * b2 - b1 * g) + c1 * b2 * (1 - c1 - b1)) := by
    linear_combination (-c1 * (1 - c1)) * htie
  have h1 : 0 ≤ g * A * a1 * (1 - a1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hg.le hA.le) ha0) (sub_nonneg.2 ha1)
  have h2 : 0 < B * (b1 * (c1 * b2 - b1 * g) + c1 * b2 * (1 - c1 - b1)) :=
    mul_pos hB (add_pos (mul_pos hb1 hW) (mul_pos (mul_pos hc1 hb2) (by linarith)))
  by_contra h; push Not at h
  linarith only [mul_nonneg hg.le h, key, h1, h2, hg, h]

theorem k0le_lexne (a b d0 d1 d2 : ℝ³)
    (h : ⟪a - b, d0⟫ ≠ 0 ∨ ⟪a - b, d1⟫ ≠ 0 ∨ ⟪a - b, d2⟫ ≠ 0) :
    LexLt3 (⟪a, d0⟫, ⟪a, d1⟫, ⟪a, d2⟫) (⟪b, d0⟫, ⟪b, d1⟫, ⟪b, d2⟫) ∨
      LexLt3 (⟪b, d0⟫, ⟪b, d1⟫, ⟪b, d2⟫) (⟪a, d0⟫, ⟪a, d1⟫, ⟪a, d2⟫) := by
  rcases h with h | h | h
  · exact k0r4z_lexne a b d0 d1 d2 (Or.inl h)
  · exact k0r4z_lexne a b d0 d1 d2 (Or.inr h)
  · exact k0e36_lexne3 a b d0 d1 d2 h

private theorem k0le_basis (a b c v : ℝ³) (h : det3 a b c ≠ 0) (ha : ⟪v, a⟫ = 0) (hb : ⟪v, b⟫ = 0)
    (hc : ⟪v, c⟫ = 0) : v = 0 := by
  simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial] at h ha hb hc
  have e0 : v 0 = 0 := by
    have : ((a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 +
      (a 0 * b 1 - a 1 * b 0) * c 2) * v 0 = 0 := by
      linear_combination (b 1 * c 2 - b 2 * c 1) * ha + (c 1 * a 2 - c 2 * a 1) * hb +
        (a 1 * b 2 - a 2 * b 1) * hc
    exact (mul_eq_zero.1 this).resolve_left h
  have e1 : v 1 = 0 := by
    have : ((a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 +
      (a 0 * b 1 - a 1 * b 0) * c 2) * v 1 = 0 := by
      linear_combination (b 2 * c 0 - b 0 * c 2) * ha + (c 2 * a 0 - c 0 * a 2) * hb +
        (a 2 * b 0 - a 0 * b 2) * hc
    exact (mul_eq_zero.1 this).resolve_left h
  have e2 : v 2 = 0 := by
    have : ((a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 +
      (a 0 * b 1 - a 1 * b 0) * c 2) * v 2 = 0 := by
      linear_combination (b 0 * c 1 - b 1 * c 0) * ha + (c 0 * a 1 - c 1 * a 0) * hb +
        (a 0 * b 1 - a 1 * b 0) * hc
    exact (mul_eq_zero.1 this).resolve_left h
  ext i; fin_cases i <;> simp [e0, e1, e2]

private theorem k0le_nz (a b c v : ℝ³) (h : det3 a b c ≠ 0) (hv : v ≠ 0) :
    ⟪v, a⟫ ≠ 0 ∨ ⟪v, b⟫ ≠ 0 ∨ ⟪v, c⟫ ≠ 0 := by
  by_contra hh; push Not at hh
  exact hv (k0le_basis a b c v h hh.1 hh.2.1 hh.2.2)

def k0le_L12 : Fin 3 → Lev := ![.pair 2 1, .pair 2 4, .pair 0 4]

private theorem k0le_ok12_1 : viewOK k0le_L12 k0tl_c01635 {0, 2, 5, 6, 7} {1, 3, 4, 8}
    [(3, 0, .neg), (4, 0, .neg), (8, 0, .neg)]
    [[(1, 0, 0, .neg)], [(3, 6, 0, .pos)], [(0, 5, 0, .neg)]] []
    [[(6, 1), (1, 6)], [(5, 3), (3, 5)]] = true := by decide

private theorem k0le_ok12_2 : viewOK k0le_L12 k0tl_c01635 {0, 2, 5, 6, 7} {1, 3, 4, 8}
    [(3, 0, .neg), (4, 0, .neg), (8, 0, .neg)]
    [[(1, 0, 0, .neg)], [(3, 6, 0, .pos)], [(5, 3, 0, .pos)]] []
    [[(6, 1), (1, 6)], [(0, 5), (5, 0)]] = true := by decide

private theorem k0le_ok12_3 : viewOK k0le_L12 k0tl_c01635 {0, 2, 5, 6, 7} {1, 3, 4, 8}
    [(3, 0, .neg), (4, 0, .neg), (8, 0, .neg)]
    [[(6, 1, 0, .pos)], [(3, 6, 0, .pos)], [(0, 5, 0, .neg)]] []
    [[(1, 0), (0, 1)], [(5, 3), (3, 5)]] = true := by decide

private theorem k0le_ok12_4 : viewOK k0le_L12 k0tl_c01635 {0, 2, 5, 6, 7} {1, 3, 4, 8}
    [(3, 0, .neg), (4, 0, .neg), (8, 0, .neg)]
    [[(6, 1, 0, .pos)], [(3, 6, 0, .pos)], [(5, 3, 0, .pos)]] []
    [[(1, 0), (0, 1)], [(0, 5), (5, 0)]] = true := by decide

private theorem lexAny_of_e12w (F : S0xFac 9 s0x_S24 x) (hD : det3 (x 2 - x 1) (x 2 - x 4) (x 0 - x 4) ≠ 0)
    (h3 : F.f 3 (x 2) < F.f 3 (x 1)) (h4 : F.f 4 (x 2) < F.f 4 (x 1))
    (h8 : F.f 8 (x 2) < F.f 8 (x 1)) (r36 : 0 < ⟪x 3 - x 6, x 2 - x 1⟫)
    (hO : ⟪x 1 - x 0, x 2 - x 1⟫ < 0 ∨ 0 < ⟪x 6 - x 1, x 2 - x 1⟫)
    (h5 : ⟪x 0 - x 5, x 2 - x 1⟫ < 0 ∨ 0 < ⟪x 5 - x 3, x 2 - x 1⟫) : Gen.LexAny F := by
  have f3 : ⟪F.N 3, x 2 - x 1⟫ < 0 := by rw [F.inner_sub]; linarith
  have f4 : ⟪F.N 4, x 2 - x 1⟫ < 0 := by rw [F.inner_sub]; linarith
  have f8 : ⟪F.N 8, x 2 - x 1⟫ < 0 := by rw [F.inner_sub]; linarith
  have nz : ∀ a b : Fin 7, a ≠ b →
      ⟪x a - x b, x 2 - x 1⟫ ≠ 0 ∨ ⟪x a - x b, x 2 - x 4⟫ ≠ 0 ∨ ⟪x a - x b, x 0 - x 4⟫ ≠ 0 :=
    fun a b h => k0le_nz _ _ _ _ hD (sub_ne_zero_of_ne F h)
  have l61 : LexRimFacts F k0le_L12 ![0, 0, 0] [[(6, 1), (1, 6)]] :=
    k0le_lexne _ _ _ _ _ (nz 6 1 (by decide))
  have l10 : LexRimFacts F k0le_L12 ![0, 0, 0] [[(1, 0), (0, 1)]] :=
    k0le_lexne _ _ _ _ _ (nz 1 0 (by decide))
  have l53 : LexRimFacts F k0le_L12 ![0, 0, 0] [[(5, 3), (3, 5)]] :=
    k0le_lexne _ _ _ _ _ (nz 5 3 (by decide))
  have l05 : LexRimFacts F k0le_L12 ![0, 0, 0] [[(0, 5), (5, 0)]] :=
    k0le_lexne _ _ _ _ _ (nz 0 5 (by decide))
  rcases hO with e1 | e2 <;> rcases h5 with e5 | e4
  · exact lexAny_of_view F k0le_L12 ![0, 0, 0] k0tl_c01635 {0, 2, 5, 6, 7} {1, 3, 4, 8}
      [(3, 0, .neg), (4, 0, .neg), (8, 0, .neg)] ⟨f3, f4, f8⟩
      [[(1, 0, 0, .neg)], [(3, 6, 0, .pos)], [(0, 5, 0, .neg)]]
      ⟨k0e36_negl _ _ _ e1, k0r4z_pos _ _ _ r36, k0e36_negl _ _ _ e5⟩
      [] trivial [[(6, 1), (1, 6)], [(5, 3), (3, 5)]] ⟨l61, l53⟩ k0le_ok12_1
  · exact lexAny_of_view F k0le_L12 ![0, 0, 0] k0tl_c01635 {0, 2, 5, 6, 7} {1, 3, 4, 8}
      [(3, 0, .neg), (4, 0, .neg), (8, 0, .neg)] ⟨f3, f4, f8⟩
      [[(1, 0, 0, .neg)], [(3, 6, 0, .pos)], [(5, 3, 0, .pos)]]
      ⟨k0e36_negl _ _ _ e1, k0r4z_pos _ _ _ r36, k0r4z_pos _ _ _ e4⟩
      [] trivial [[(6, 1), (1, 6)], [(0, 5), (5, 0)]] ⟨l61, l05⟩ k0le_ok12_2
  · exact lexAny_of_view F k0le_L12 ![0, 0, 0] k0tl_c01635 {0, 2, 5, 6, 7} {1, 3, 4, 8}
      [(3, 0, .neg), (4, 0, .neg), (8, 0, .neg)] ⟨f3, f4, f8⟩
      [[(6, 1, 0, .pos)], [(3, 6, 0, .pos)], [(0, 5, 0, .neg)]]
      ⟨k0r4z_pos _ _ _ e2, k0r4z_pos _ _ _ r36, k0e36_negl _ _ _ e5⟩
      [] trivial [[(1, 0), (0, 1)], [(5, 3), (3, 5)]] ⟨l10, l53⟩ k0le_ok12_3
  · exact lexAny_of_view F k0le_L12 ![0, 0, 0] k0tl_c01635 {0, 2, 5, 6, 7} {1, 3, 4, 8}
      [(3, 0, .neg), (4, 0, .neg), (8, 0, .neg)] ⟨f3, f4, f8⟩
      [[(6, 1, 0, .pos)], [(3, 6, 0, .pos)], [(5, 3, 0, .pos)]]
      ⟨k0r4z_pos _ _ _ e2, k0r4z_pos _ _ _ r36, k0r4z_pos _ _ _ e4⟩
      [] trivial [[(1, 0), (0, 1)], [(0, 5), (5, 0)]] ⟨l10, l05⟩ k0le_ok12_4

private theorem k0le_h5 (p q z0 z3 : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hz3 : 0 < z3)
    (hpq : 1 < p + q) :
    (1 - p) * z0 - q * z3 < 0 ∨ 0 < p * z0 + (q - 1) * z3 := by
  by_contra hh; push Not at hh
  obtain ⟨h1, h2⟩ := hh
  linarith only [mul_nonneg hp.le h1, mul_nonneg (sub_nonneg.2 hp1) (neg_nonneg.2 h2),
    mul_pos hz3 (sub_pos.2 hpq), hp, h1, hp1, h2, hz3, hpq]

set_option maxHeartbeats 1000000 in
private theorem k0R4_tie_core (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (ha1 : a1 ≤ 1) (ha12 : a1 < a2) (hbb : b1 < b2) (hcg : c1 < g) (hbc : b1 + c1 < 1)
    (hp1 : p ≤ 1) (hpq : 1 < p + q) (hO : ¬ H24K.SAT.OB1 x)
    (hr : vmC x / vmB x = b2 / g) : Gen.LexAny F := by
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have hC : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ :=
    k0fc_pos_inner (sub_ne_zero.mpr (k0fc_ne_of_facet F 1 6 4 (by decide) (by decide)))
  have hW := (k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5).1
  have hv := k0fc_hv_all (x := x) a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have ip := k0e43_ipij h3 _ _ _ hv
  have hO' : 0 < ⟪x 0 - x 1, x 2 - x 1⟫ ∨ 0 < ⟪x 0 - x 1, x 6 - x 1⟫ ∨
      0 < ⟪x 2 - x 1, x 6 - x 1⟫ := by
    unfold H24K.SAT.OB1 at hO
    simp only [not_and_or, not_le] at hO
    exact hO
  have f3 : F.f 3 (x 2) < F.f 3 (x 1) := by
    have K1 := k0fc_f_lin F 3 1 a1 b1 c1 hx1
    have K2 := k0fc_f_lin F 3 2 a2 b2 g hx2
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide), F.zero 3 3 (by decide)] at K1 K2
    have n6 := F.neg 3 6 (by decide)
    linarith only [mul_pos (sub_pos.2 hcg) (neg_pos.2 n6), K1, K2, hcg, n6]
  have f4 : F.f 4 (x 2) < F.f 4 (x 1) := by
    have K1 := k0fc_f_lin F 4 1 a1 b1 c1 hx1
    have K2 := k0fc_f_lin F 4 2 a2 b2 g hx2
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at K1 K2
    have n3 := F.neg 4 3 (by decide)
    linarith only [mul_pos (sub_pos.2 hbb) (neg_pos.2 n3), K1, K2, hbb, n3]
  have f8 : F.f 8 (x 2) < F.f 8 (x 1) := by
    have K1 := k0fc_f_lin F 8 1 a1 b1 c1 hx1
    have K2 := k0fc_f_lin F 8 2 a2 b2 g hx2
    rw [F.zero 8 4 (by decide), F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at K1 K2
    have n0 := F.neg 8 0 (by decide)
    linarith only [mul_pos (sub_pos.2 ha12) (neg_pos.2 n0), K1, K2, ha12, n0]
  have hD' : det3 (x 2 - x 1) (x 2 - x 4) (x 0 - x 4) ≠ 0 := by
    have e1 : x 2 - x 1 = (a2 - a1) • (x 0 - x 4) + (b2 - b1) • (x 3 - x 4) +
        (g - c1) • (x 6 - x 4) := by
      rw [show x 2 - x 1 = (x 2 - x 4) - (x 1 - x 4) by abel, hx2, hx1]; module
    have hh := k0fc_detU_coord (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) 0 (a2 - a1) (b2 - b1) (g - c1)
      a2 b2 g
    simp only [zero_smul, add_zero] at hh
    rw [e1, hx2, hh]
    refine mul_ne_zero hD ?_
    have : (b2 - b1) * g - (g - c1) * b2 - 0 * ((a2 - a1) * g - (g - c1) * a2) =
        b2 * c1 - b1 * g := by ring
    rw [this]; exact hW.ne'
  simp only [vmB, vmC] at hr
  generalize ⟪x 0 - x 4, x 0 - x 4⟫ = A at hα ip
  generalize ⟪x 3 - x 4, x 3 - x 4⟫ = B at hβ ip hr
  generalize ⟪x 6 - x 4, x 6 - x 4⟫ = C at hC ip hr
  have htie : C * g = B * b2 := by
    rw [div_eq_div_iff hβ.ne' pg.ne'] at hr; linarith
  have e36 : ⟪x 3 - x 6, x 2 - x 1⟫ = B * (b2 - b1) - C * (g - c1) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have r36 : 0 < ⟪x 3 - x 6, x 2 - x 1⟫ := by
    have key : g * (B * (b2 - b1) - C * (g - c1)) = B * (b2 * c1 - b1 * g) := by
      linear_combination (-(g - c1)) * htie
    rw [e36]
    by_contra h; push Not at h
    linarith only [mul_nonneg pg.le (neg_nonneg.2 h), mul_pos hβ hW, key, pg, h, hβ, hW]
  have e10 : ⟪x 1 - x 0, x 2 - x 1⟫ = -⟪x 0 - x 1, x 2 - x 1⟫ := by
    rw [← inner_neg_left, neg_sub]
  have e61 : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have d016 : ⟪x 0 - x 1, x 6 - x 1⟫ = -A * a1 * (1 - a1) + B * b1 ^ 2 - C * c1 * (1 - c1) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have hOd : ⟪x 1 - x 0, x 2 - x 1⟫ < 0 ∨ 0 < ⟪x 6 - x 1, x 2 - x 1⟫ := by
    rcases hO' with h | h | h
    · left; rw [e10]; linarith
    · exfalso
      have := k0tie_d016_neg A B C a1 b1 c1 b2 g hα hβ pg pa1.le ha1 pb1 pc1 hbc (by linarith [hW]) htie
      linarith
    · right; rw [e61]; exact h
  have e05 : ⟪x 0 - x 5, x 2 - x 1⟫ = A * (1 - p) * (a2 - a1) - B * q * (b2 - b1) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have e53 : ⟪x 5 - x 3, x 2 - x 1⟫ = A * p * (a2 - a1) + B * (q - 1) * (b2 - b1) := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have h5 : ⟪x 0 - x 5, x 2 - x 1⟫ < 0 ∨ 0 < ⟪x 5 - x 3, x 2 - x 1⟫ := by
    rw [e05, e53]
    have hz0 : 0 < A * (a2 - a1) := mul_pos hα (by linarith [ha12])
    have hz3 : 0 < B * (b2 - b1) := mul_pos hβ (sub_pos.2 hbb)
    have := k0le_h5 p q (A * (a2 - a1)) (B * (b2 - b1)) pp hp1 hz3 hpq
    rcases this with h | h
    · left; linarith
    · right; linarith
  exact lexAny_of_e12w F hD' f3 f4 f8 r36 hOd h5


private theorem k0R4_tie_V (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hV : a1 < 1 ∧ a1 < a2) (hbb : b1 < b2) (hcg : c1 < g) (hbc : b1 + c1 < 1)
    (hp1 : p ≤ 1) (hpq : 1 < p + q) (hO : ¬ H24K.SAT.OB1 x)
    (hr : vmC x / vmB x = b2 / g) : Gen.LexAny F :=
  k0R4_tie_core F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hV.1.le hV.2 hbb hcg hbc hp1 hpq hO hr

/-- The Q2 z2 tie (`p = 1`, `C g = B b2`) with `a1 ≤ 1 < a2`, `g ≥ 1`, in the K0 frame. -/
theorem k0R4_Q2_tie_c (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = (1 : ℝ) • (x 0 - x 4) + q • (x 3 - x 4))
    (ha1 : a1 ≤ 1) (ha2 : 1 < a2) (hg1 : 1 ≤ g) (hbc : b1 + c1 < 1)
    (hO : ¬ H24K.SAT.OB1 x) (hr : vmC x / vmB x = b2 / g) : Gen.LexAny F := by
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g 1 q hx1 hx2 hx5
  have hW := (k0ws_fac F a1 b1 c1 a2 b2 g 1 q hx1 hx2 hx5).1
  have hbb : b1 < b2 := by
    by_contra h; push Not at h
    linarith only [mul_nonneg pb1.le (sub_nonneg.2 hg1), mul_nonneg pc1.le (sub_nonneg.2 h),
      mul_pos pb1 (by linarith : (0 : ℝ) < 1 - c1), hW, pb1, hg1, pc1, h, hbc]
  exact k0R4_tie_core F h3 a1 b1 c1 a2 b2 g 1 q hx1 hx2 hx5 ha1 (by linarith) hbb
    (by linarith) hbc le_rfl (by linarith) hO hr

/-! ## Letter e54n: view (x5 - x4, x0 - x1, x0 - x3), cycle 0 2 3 4 -/

def k0le_L54n : Fin 3 → Lev := ![.pair 5 4, .pair 0 1, .pair 0 3]

private theorem k0le_ok54n : viewOK k0le_L54n k0e36_cm {2, 3, 6} {0, 1, 4, 5, 7, 8}
    [(0, 0, .neg), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)]
    [[(2, 0, 0, .pos)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [[(3, 2), (2, 3)]] = true := by decide

theorem lexAny_of_e54n (F : S0xFac 9 s0x_S24 x) (h0 : ⟪F.N 0, x 5 - x 4⟫ < 0)
    (h1 : ⟪F.N 1, x 5 - x 4⟫ < 0) (h5 : ⟪F.N 5, x 5 - x 4⟫ < 0) (h7 : ⟪F.N 7, x 5 - x 4⟫ < 0)
    (r02 : 0 < ⟪x 2 - x 0, x 5 - x 4⟫) (r34 : ⟪x 4 - x 3, x 5 - x 4⟫ < 0)
    (r40 : 0 < ⟪x 0 - x 4, x 5 - x 4⟫)
    (r23 : ⟪x 3 - x 2, x 5 - x 4⟫ ≠ 0 ∨ ⟪x 3 - x 2, x 0 - x 1⟫ ≠ 0 ∨ ⟪x 3 - x 2, x 0 - x 3⟫ ≠ 0) :
    Gen.LexAny F :=
  lexAny_of_view F k0le_L54n ![0, 0, 0] k0e36_cm {2, 3, 6} {0, 1, 4, 5, 7, 8}
    [(0, 0, .neg), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)] ⟨h0, h1, h5, h7⟩
    [[(2, 0, 0, .pos)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]]
    ⟨k0r4z_pos _ _ _ r02, k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
    [] trivial [[(3, 2), (2, 3)]] (k0le_lexne _ _ _ _ _ r23) k0le_ok54n

set_option maxHeartbeats 1000000 in
theorem k0R4_split_b2'' (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht1 : 1 < t) (hs1 : s ≤ 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb2 : t * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) < oblX0 x 4)
    (hA : ¬ K0CornA x) (hB : ¬ K0CornB x) (hO : ¬ H24K.SAT.OB1 x)
    : Gen.LexAny F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5⟩ := k0vb_coords F hc hRA hdec
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  obtain ⟨htq, htp, hq0, hq1, hp0, hp1, hpq, hps, hpS⟩ := k0R4_pq h3 hα hβ hx5 hdec hs ht1 hs1
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2'⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  have hmu : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2']; module
  obtain ⟨hGa, hBe⟩ := k0vb_vm F h3 a2 b2 g hx2
  have hAl := k0g1t_vmAl F h3 a2 b2 g hx2
  have hDKe := k0_mu_DK F hmu
  have hmuB := k0vb_mu_B3 F hmu
  have hmut : t < mu := by
    by_contra h; push Not at h
    linarith only [mul_nonneg (sub_nonneg.2 h) hB3.le, hb2, hmuB, h, hB3]
  have hmu1 : 1 < mu := lt_trans ht1 hmut
  have hDK : k0DK x < 0 := by
    rw [hDKe]; nlinarith only [hb2, hmuB, ht1, hB3]
  have hb2g : 1 < b2 := by
    rw [hb2']; linarith only [mul_pos (sub_pos.2 hmut) hq0, htq, hmut, hq0]
  have hb1c1 := k0r4x_b1c1 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hq1 hB2
  have hc1 : c1 < 1 := by linarith
  have hb1 : b1 < 1 := by linarith
  have hg1 : 1 ≤ g := k0R4_g_ge1 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hb2g hc1 hA
  have hbb : b1 < b2 := by linarith
  have hcg : c1 < g := by linarith
  by_cases hV : a1 < 1 ∧ a1 < a2
  · have hf0 := k0vb_f0_sep F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hV.1 hV.2 hbb hcg
    have hA4 : 0 ≤ (1 - c1) * b2 + (g - 1) * b1 := by
      linarith only [mul_pos (sub_pos.2 hc1) pb2, mul_nonneg (sub_nonneg.2 hg1) pb1.le, hc1, pb2,
        hg1, pb1]
    obtain ⟨hE1, hE5⟩ := k0vb_f15e F
    have hW1 := k0vb_f1w F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hg1
    have hW5 := k0vb_f5w F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hA4 hg1
    obtain ⟨hE2, hW2, hS2⟩ := k0vb_f2 F pg hmu1.le hs1 hdec hmu
    obtain ⟨hE6, hW6⟩ := k0vb_f6 F pg hmu1.le hmu
    have hW2' := hS2 (Or.inr hmu1)
    by_cases hr : vmC x / vmB x = vmBe x / vmGa x
    · by_cases ha2g : 1 ≤ a2
      · obtain ⟨t0, t1, t5, t2, t6⟩ := k0_tcU_of_cone F hf0.1 hf0.2.le hE1 hW1.le hE5 hW5.le hE2 hW2
          (Or.inr hW2') hE6 hW6
        have hk7 : 0 < wKap7 x := by
          unfold wKap7; rw [hGa, hBe, hAl]; exact div_pos (by linarith) pa2
        exact tcb_ge1 F hc hRA hdec hk7 hr t0 t1 t5 t2 t6 (by rw [hAl]; exact ha2g) (by rw [hGa]; exact pg)
      · have ha2lt : a2 < 1 := not_le.1 ha2g
        by_cases hg' : 1 < g
        · exact absurd (k0_a2_ge1 F h3 a1 b1 c1 a2 b2 g p q mu hx1 hx2 hx5 hV.1 hg' hB hmu1.le hp1 ha2)
            (not_le.2 ha2lt)
        · exact k0R4_tie_V F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hV hbb hcg hb1c1 hp1 hpq hO
            (by rw [hBe, hGa] at hr; exact hr)
    · exact lexAny_of_vbc5_cone F hc hRA hdec (by rw [hBe]; exact pb2) (by rw [hGa]; exact pg)
        hf0.1 hf0.2.le hE1 hW1.le hE5 hW5.le hE2 hW2 (Or.inr hW2') hE6 hW6 hr
  · have hP : 1 ≤ a1 ∨ a2 ≤ a1 := by
      by_contra h; push Not at h
      exact hV ⟨h.1, by linarith [h.2]⟩
    have h4 := k0R4_a4_gt1 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hg1 hc1
    by_cases hreg : vmAl x / vmGa x < vmC x / vmA x * (1 - 1 / oblX0 x 4)
    · exact lexAny_of_vmAC F hkJ hc hRA hdec hs h4 ht1.le hDK
        (k0R4_h7 F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 (by linarith)) hreg
    · obtain ⟨hf2, hf3, hf6⟩ := k0R4_pd1_facets F a1 b1 c1 a2 b2 g p q mu hx1 hx2 hx5 ha2 hb2' hmu1.le hp1 hq1 hc1
      exact lexAny_of_P_D1 F hc hRA hdec hf2 hf3 hf6
        (k0R4_D1a F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hO hbb hcg hP)
        (Or.inr (k0R4_D1b F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hb2g.le hg1 hc1 hAl hGa hreg))



end Minimality.T24.K0fc
