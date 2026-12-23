module

public import MathlibSubset
public import Minimality.Type24OffOB1K0R4E36
public import Minimality.Type24OffOB1K0R4Split
public import Minimality.Type24OffOB1K0TieLetters

/-!
# Type24OffOB1K0TieWrap

K0 tie wrappers: amended edge letters lexAny_of_e54x / e54g1 (e23 >= 0 via free level x3 - x2; g = 1 variant), e62' (facet 3 tie, level 1 by membership), e32ap / e32a0 / e32b0 (T1' views), and frame wrappers k0Q2_cornC, k0Q2_g_ge1, k0R4_Q2_rest (Q2 F0 >= 0 residue) and k0G1_T1p (G1 T1' tie, Z05 != 0, F1 >= 0).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.LexCell Minimality.T24.ViewGen Minimality.T24.K0fc

namespace Minimality.T24.K0fc

variable {x : Fin 7 → ℝ³}

def k0wl_L54 : Fin 3 → Lev := ![.pair 5 4, .pair 0 1, .pair 3 2]

private theorem k0wl_ok54A_1 : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .pos)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

private theorem k0wl_ok54A_1p : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .zero)], [(3, 2, 1, .pos)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

private theorem k0wl_ok54A_1n : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .zero)], [(3, 2, 1, .neg)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

private theorem k0wl_ok54A_10 : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .zero)], [(3, 2, 1, .zero)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

private theorem k0wl_ok54A_2 : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)]
    [[(1, 0, 0, .pos)], [(3, 2, 0, .neg)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

private theorem k0wl_ok54B_1 : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .zero), (7, 0, .zero), (7, 1, .neg)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .pos)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

private theorem k0wl_ok54B_1p : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .zero), (7, 0, .zero), (7, 1, .neg)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .zero)], [(3, 2, 1, .pos)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

private theorem k0wl_ok54B_1n : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .zero), (7, 0, .zero), (7, 1, .neg)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .zero)], [(3, 2, 1, .neg)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

private theorem k0wl_ok54B_10 : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .zero), (7, 0, .zero), (7, 1, .neg)]
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .zero)], [(3, 2, 1, .zero)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

private theorem k0wl_ok54B_2 : viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .zero), (7, 0, .zero), (7, 1, .neg)]
    [[(1, 0, 0, .pos)], [(3, 2, 0, .neg)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] []
    [] = true := by decide

theorem lexAny_of_e54x (F : S0xFac 9 s0x_S24 x) (h5 : ⟪F.N 5, x 5 - x 4⟫ < 0) (h7 : ⟪F.N 7, x 5 - x 4⟫ < 0)
    (h0 : 0 < ⟪F.N 0, x 5 - x 4⟫) (h1 : ⟪F.N 1, x 5 - x 4⟫ < 0)
    (r34 : ⟪x 4 - x 3, x 5 - x 4⟫ < 0) (r40 : 0 < ⟪x 0 - x 4, x 5 - x 4⟫)
    (rim : (0 < ⟪x 1 - x 0, x 5 - x 4⟫ ∧ 0 < ⟪x 2 - x 1, x 5 - x 4⟫ ∧ 0 ≤ ⟪x 3 - x 2, x 5 - x 4⟫) ∨
      (0 < ⟪x 1 - x 0, x 5 - x 4⟫ ∧ ⟪x 3 - x 2, x 5 - x 4⟫ < 0)) : Gen.LexAny F := by
  have go : ∀ (rf : List (List RimAtom)), viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)] rf [] [] = true →
      RimFacts F k0wl_L54 ![0, 0, 0] rf → Gen.LexAny F :=
    fun rf hok hrf => lexAny_of_view F k0wl_L54 ![0, 0, 0] k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8}
      [(0, 0, .pos), (1, 0, .neg), (5, 0, .neg), (7, 0, .neg)] ⟨h0, h1, h5, h7⟩ rf hrf [] trivial [] trivial hok
  rcases rim with ⟨e01, e12, e23⟩ | ⟨e01, e23⟩
  · rcases e23.eq_or_lt with h | h
    · rcases lt_trichotomy ⟪x 3 - x 2, x 0 - x 1⟫ 0 with hl | hl | hl
      · exact go _ k0wl_ok54A_1n ⟨k0r4z_pos _ _ _ e01, k0r4z_pos _ _ _ e12, k0r4z_zero _ _ _ h.symm,
          k0e36_negl _ _ _ hl, k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
      · exact go _ k0wl_ok54A_10 ⟨k0r4z_pos _ _ _ e01, k0r4z_pos _ _ _ e12, k0r4z_zero _ _ _ h.symm,
          k0r4z_zero _ _ _ hl, k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
      · exact go _ k0wl_ok54A_1p ⟨k0r4z_pos _ _ _ e01, k0r4z_pos _ _ _ e12, k0r4z_zero _ _ _ h.symm,
          k0r4z_pos _ _ _ hl, k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
    · exact go _ k0wl_ok54A_1 ⟨k0r4z_pos _ _ _ e01, k0r4z_pos _ _ _ e12, k0r4z_pos _ _ _ h,
        k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
  · exact go _ k0wl_ok54A_2 ⟨k0r4z_pos _ _ _ e01, k0e36_negl _ _ _ e23, k0e36_negl _ _ _ r34,
      k0r4z_pos _ _ _ r40⟩

theorem lexAny_of_e54g1 (F : S0xFac 9 s0x_S24 x) (h5 : ⟪F.N 5, x 5 - x 4⟫ = 0) (h7 : ⟪F.N 7, x 5 - x 4⟫ = 0)
    (h7' : ⟪F.N 7, x 0 - x 1⟫ < 0)
    (h0 : 0 < ⟪F.N 0, x 5 - x 4⟫) (h1 : ⟪F.N 1, x 5 - x 4⟫ < 0)
    (r34 : ⟪x 4 - x 3, x 5 - x 4⟫ < 0) (r40 : 0 < ⟪x 0 - x 4, x 5 - x 4⟫)
    (rim : (0 < ⟪x 1 - x 0, x 5 - x 4⟫ ∧ 0 < ⟪x 2 - x 1, x 5 - x 4⟫ ∧ 0 ≤ ⟪x 3 - x 2, x 5 - x 4⟫) ∨
      (0 < ⟪x 1 - x 0, x 5 - x 4⟫ ∧ ⟪x 3 - x 2, x 5 - x 4⟫ < 0)) : Gen.LexAny F := by
  have go : ∀ (rf : List (List RimAtom)), viewOK k0wl_L54 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} [(0, 0, .pos), (1, 0, .neg), (5, 0, .zero), (7, 0, .zero), (7, 1, .neg)] rf [] [] = true →
      RimFacts F k0wl_L54 ![0, 0, 0] rf → Gen.LexAny F :=
    fun rf hok hrf => lexAny_of_view F k0wl_L54 ![0, 0, 0] k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8}
      [(0, 0, .pos), (1, 0, .neg), (5, 0, .zero), (7, 0, .zero), (7, 1, .neg)] ⟨h0, h1, h5, h7, h7'⟩ rf hrf [] trivial [] trivial hok
  rcases rim with ⟨e01, e12, e23⟩ | ⟨e01, e23⟩
  · rcases e23.eq_or_lt with h | h
    · rcases lt_trichotomy ⟪x 3 - x 2, x 0 - x 1⟫ 0 with hl | hl | hl
      · exact go _ k0wl_ok54B_1n ⟨k0r4z_pos _ _ _ e01, k0r4z_pos _ _ _ e12, k0r4z_zero _ _ _ h.symm,
          k0e36_negl _ _ _ hl, k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
      · exact go _ k0wl_ok54B_10 ⟨k0r4z_pos _ _ _ e01, k0r4z_pos _ _ _ e12, k0r4z_zero _ _ _ h.symm,
          k0r4z_zero _ _ _ hl, k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
      · exact go _ k0wl_ok54B_1p ⟨k0r4z_pos _ _ _ e01, k0r4z_pos _ _ _ e12, k0r4z_zero _ _ _ h.symm,
          k0r4z_pos _ _ _ hl, k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
    · exact go _ k0wl_ok54B_1 ⟨k0r4z_pos _ _ _ e01, k0r4z_pos _ _ _ e12, k0r4z_pos _ _ _ h,
        k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
  · exact go _ k0wl_ok54B_2 ⟨k0r4z_pos _ _ _ e01, k0e36_negl _ _ _ e23, k0e36_negl _ _ _ r34,
      k0r4z_pos _ _ _ r40⟩
/-! ### e62' : facet 3 tie at level 0, level 1 positive by membership -/

/-! ### e32a' (levels x3 - x2, x3 - x6, x1 - x0) and e32b0 (facet 1 tie) -/

/-! e32b0: e32b with facet 1 tied at level 0 (level 1 `x0 - x2` is positive by membership). -/

private theorem k0Q2_cornC (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (ha2 : 1 < a2) (hc1 : c1 < 1) (hg : g < 1) : K0CornC x := by
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨hα, hβ, -⟩ := k0fc_frame_facts F h3
  have hγ : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := (vm_ABC_pos F).2.2
  have I := k0vb_inner_all h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi4 hi6 hi0
    rw [(I i).2.1]
    exact mul_pos (k0vb_cB_pos pb1 pb2 pq i hi4 hi0 hi6) hβ
  · intro i
    rw [(I i).2.2, (I i).1]
    have hA : 0 ≤ k0fc_cA a1 a2 p i := by
      fin_cases i <;> simp [k0fc_cA] <;> linarith
    exact ⟨mul_nonneg (k0vb_cC_nn pc1.le pg.le i) hγ.le, mul_nonneg hA hα.le⟩
  · intro i hi
    rw [(I i).2.2]
    have := k0vb_cC_lt hc1 hg i hi
    nlinarith
  · refine ⟨2, ?_⟩
    rw [(I 2).1]
    have : k0fc_cA a1 a2 p 2 = a2 := by simp [k0fc_cA]
    rw [this]; nlinarith

theorem k0Q2_g_ge1 (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) (hq1 : q < 1)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (ha2 : 1 < a2) (hC : ¬ K0CornC x) : 1 ≤ g := by
  by_contra hg; push Not at hg
  obtain ⟨pa1, pb1, pc1, -⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have hb := k0r4x_b1c1 F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 hq1 hB2
  exact hC (k0Q2_cornC F h3 a1 b1 c1 a2 b2 g p q hx1 hx2 hx5 ha2 (by linarith) hg)

theorem k0wl_ip (h3 : K0Orth3 x) (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4)) (i j k l : Fin 7) :
    ⟪x i - x j, x k - x l⟫ =
      (k0fc_cA a1 a2 p i - k0fc_cA a1 a2 p j) * (k0fc_cA a1 a2 p k - k0fc_cA a1 a2 p l) * ⟪x 0 - x 4, x 0 - x 4⟫ +
      (k0fc_cB b1 b2 q i - k0fc_cB b1 b2 q j) * (k0fc_cB b1 b2 q k - k0fc_cB b1 b2 q l) * ⟪x 3 - x 4, x 3 - x 4⟫ +
      (k0fc_cC c1 g i - k0fc_cC c1 g j) * (k0fc_cC c1 g k - k0fc_cC c1 g l) * ⟪x 6 - x 4, x 6 - x 4⟫ :=
  k0e43_ipij h3 _ _ _ (k0fc_hv_all a1 b1 c1 a2 b2 g p q hx1 hx2 hx5) i j k l

end Minimality.T24.K0fc
