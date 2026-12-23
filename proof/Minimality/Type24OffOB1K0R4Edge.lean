module

public import MathlibSubset
public import Minimality.Type24OffOB1K0R4Window
public import Minimality.Type24OffOB1K0SEdge

/-!
# Type24OffOB1K0R4Edge

Metric-free edge-view lex letters for the last R4 strata of the K0 residue: lexAny_of_e32 (view along 3-2, b2 = 1, k0R4_b2_eq1), lexAny_of_e52 (view along 5-2, S stratum with t > 1, k0S_e52), and k0R4_split_b2' (k0R4_split_b2 with the VBC5 tie hypothesis only needed at vmGa = 1).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.LexCell Minimality.T24.ViewGen Minimality.T24.K0fc

namespace Minimality.T24.K0fc

variable {x : Fin 7 → ℝ³}

private theorem k0r4z_neg (a b d : ℝ³) (h : 0 < ⟪b - a, d⟫) : CmpRel .neg ⟪a, d⟫ ⟪b, d⟫ := by
  rw [inner_sub_left] at h; show ⟪a, d⟫ < ⟪b, d⟫; linarith

theorem k0r4z_pos (a b d : ℝ³) (h : 0 < ⟪a - b, d⟫) : CmpRel .pos ⟪a, d⟫ ⟪b, d⟫ := by
  rw [inner_sub_left] at h; show ⟪b, d⟫ < ⟪a, d⟫; linarith

theorem k0r4z_zero (a b d : ℝ³) (h : ⟪a - b, d⟫ = 0) : CmpRel .zero ⟪a, d⟫ ⟪b, d⟫ := by
  rw [inner_sub_left] at h; show ⟪a, d⟫ = ⟪b, d⟫; linarith

theorem k0r4z_lexne (a b d0 d1 d2 : ℝ³) (h : ⟪a - b, d0⟫ ≠ 0 ∨ ⟪a - b, d1⟫ ≠ 0) :
    LexLt3 (⟪a, d0⟫, ⟪a, d1⟫, ⟪a, d2⟫) (⟪b, d0⟫, ⟪b, d1⟫, ⟪b, d2⟫) ∨
      LexLt3 (⟪b, d0⟫, ⟪b, d1⟫, ⟪b, d2⟫) (⟪a, d0⟫, ⟪a, d1⟫, ⟪a, d2⟫) := by
  simp only [inner_sub_left, ne_eq, sub_eq_zero] at h
  unfold LexLt3 LexPos3
  simp only
  by_cases h0 : ⟪a, d0⟫ = ⟪b, d0⟫
  · rcases h with h | h
    · exact absurd h0 h
    · rcases lt_or_gt_of_ne h with h | h
      · left; right; exact ⟨by linarith, Or.inl (by linarith)⟩
      · right; right; exact ⟨by linarith, Or.inl (by linarith)⟩
  · rcases lt_or_gt_of_ne h0 with h | h
    · left; left; linarith
    · right; left; linarith

/-! ## Letter LQ1: edge view along 3-2 -/

def k0r4z_L32 : Fin 3 → Lev := ![.pair 3 2, .pair 0 3, .pair 4 0]
def k0r4z_c0536 : ZMod 4 → Fin 7 := ![0, 5, 3, 6]

private theorem k0r4z_ok32 : viewOK k0r4z_L32 k0r4z_c0536 {3, 4, 8} {0, 1, 2, 5, 6, 7}
    [(1, 0, .neg), (4, 0, .zero)] [[(0, 5, 0, .neg)], [(5, 3, 0, .neg)], [(6, 3, 0, .neg)]] []
    [[(6, 0), (0, 6)]] = true := by
  decide

private theorem lexAny_of_e32 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪F.N 4, x 3 - x 2⟫ = 0) (h1 : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (r05 : 0 < ⟪x 5 - x 0, x 3 - x 2⟫) (r53 : 0 < ⟪x 3 - x 5, x 3 - x 2⟫) (r36 : 0 < ⟪x 3 - x 6, x 3 - x 2⟫)
    (r60 : ⟪x 6 - x 0, x 3 - x 2⟫ ≠ 0 ∨ ⟪x 6 - x 0, x 0 - x 3⟫ ≠ 0) : Gen.LexAny F :=
  lexAny_of_view F k0r4z_L32 ![0, 0, 0] k0r4z_c0536 {3, 4, 8} {0, 1, 2, 5, 6, 7}
    [(1, 0, .neg), (4, 0, .zero)] ⟨h1, h4⟩
    [[(0, 5, 0, .neg)], [(5, 3, 0, .neg)], [(6, 3, 0, .neg)]]
    ⟨k0r4z_neg _ _ _ r05, k0r4z_neg _ _ _ r53, k0r4z_neg _ _ _ r36⟩
    [] trivial [[(6, 0), (0, 6)]] (k0r4z_lexne _ _ _ _ _ r60) k0r4z_ok32

/-! ## Letter LS: edge view along 5-2 -/

def k0r4z_L52 : Fin 3 → Lev := ![.pair 5 2, .pair 4 3, .pair 4 0]

private theorem k0r4z_ok52 : viewOK k0r4z_L52 k0r4z_c0536 {3, 4, 8} {0, 1, 2, 5, 6, 7}
    [(4, 0, .zero), (8, 0, .zero), (1, 0, .neg), (2, 1, .zero)]
    [[(0, 5, 0, .zero)], [(3, 5, 0, .zero)], [(0, 6, 0, .pos)], [(3, 6, 0, .pos)], [(0, 5, 1, .pos)],
      [(5, 3, 1, .pos)]] [] [] = true := by
  decide

private theorem lexAny_of_e52 (F : S0xFac 9 s0x_S24 x) (h2 : ⟪F.N 2, x 4 - x 3⟫ = 0) (h4 : ⟪F.N 4, x 5 - x 2⟫ = 0)
    (h8 : ⟪F.N 8, x 5 - x 2⟫ = 0) (h1 : ⟪F.N 1, x 5 - x 2⟫ < 0)
    (z0 : ⟪x 0 - x 5, x 5 - x 2⟫ = 0) (z3 : ⟪x 3 - x 5, x 5 - x 2⟫ = 0)
    (r06 : 0 < ⟪x 0 - x 6, x 5 - x 2⟫) (r36 : 0 < ⟪x 3 - x 6, x 5 - x 2⟫)
    (r05 : 0 < ⟪x 0 - x 5, x 4 - x 3⟫) (r53 : 0 < ⟪x 5 - x 3, x 4 - x 3⟫) : Gen.LexAny F :=
  lexAny_of_view F k0r4z_L52 ![0, 0, 0] k0r4z_c0536 {3, 4, 8} {0, 1, 2, 5, 6, 7}
    [(4, 0, .zero), (8, 0, .zero), (1, 0, .neg), (2, 1, .zero)] ⟨h4, h8, h1, h2⟩
    [[(0, 5, 0, .zero)], [(3, 5, 0, .zero)], [(0, 6, 0, .pos)], [(3, 6, 0, .pos)], [(0, 5, 1, .pos)],
      [(5, 3, 1, .pos)]]
    ⟨k0r4z_zero _ _ _ z0, k0r4z_zero _ _ _ z3, k0r4z_pos _ _ _ r06, k0r4z_pos _ _ _ r36,
      k0r4z_pos _ _ _ r05, k0r4z_pos _ _ _ r53⟩
    [] trivial [] trivial k0r4z_ok52

/-! ## Wirings -/

set_option maxHeartbeats 800000 in
theorem k0S_e52 (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) {t : ℝ}
    (hdec : x 3 - x 0 = (x 4 - x 0) + t • (x 5 - x 0)) (ht1 : 1 < t)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hDK : k0DK x = 0) : Gen.LexAny F := by
  obtain ⟨hA, hB, hD⟩ := k0fc_frame_facts F h3
  have hC : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ :=
    k0fc_pos_inner (sub_ne_zero.mpr (k0fc_ne_of_facet F 1 6 4 (by decide) (by decide)))
  have ht : 0 < t := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = t⁻¹ := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact inv_pos.2 ht
  have hq1 : q < 1 := by rw [hq]; exact (inv_lt_one₀ ht).2 ht1
  have hx5 : x 5 - x 4 = (1 : ℝ) • (x 0 - x 4) + q • (x 3 - x 4) := by rw [hq]; exact k0e43_hx5 ht hdec
  have hb := k0e43_hb hdec
  obtain ⟨a1, b1, c1, hx1⟩ := k0e43_rep _ _ _ (x 1 - x 4) h3.1 h3.2.1 h3.2.2 hA hB hC hD
  obtain ⟨a2, b2, g, hx2⟩ := k0e43_rep _ _ _ (x 2 - x 4) h3.1 h3.2.1 h3.2.2 hA hB hC hD
  have hb2 : b2 = q * a2 := by
    have v5 : x 5 - x 6 = (1 : ℝ) • (x 0 - x 4) + q • (x 3 - x 4) + (-1 : ℝ) • (x 6 - x 4) := by
      rw [show x 5 - x 6 = (x 5 - x 4) - (x 6 - x 4) by abel, hx5]; module
    have v2 : x 2 - x 6 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + (g - 1) • (x 6 - x 4) := by
      rw [show x 2 - x 6 = (x 2 - x 4) - (x 6 - x 4) by abel, hx2]; module
    have v4 : x 4 - x 6 = (0 : ℝ) • (x 0 - x 4) + (0 : ℝ) • (x 3 - x 4) + (-1 : ℝ) • (x 6 - x 4) := by
      rw [show x 4 - x 6 = -(x 6 - x 4) by abel]; module
    rw [v5, v2, v4, k0ws_det3_coord] at hkJ
    have := (mul_eq_zero.1 hkJ).resolve_left hD
    unfold k0ws_cd at this
    linarith
  subst hb2
  obtain ⟨hF04, hF06, hF03, hF13, hF54, hF71, hF66⟩ := k0ws_fac F a1 b1 c1 a2 (q * a2) g 1 q hx1 hx2 hx5
  have hmu := k0e43_mu hD a1 b1 c1 a2 q g hx1 hx2 hx5 hF06
  have ha4 : 0 < oblX0 x 4 := by
    rw [(k0ws_obl_vals hD a1 b1 c1 a2 (q * a2) g 1 q hx1 hx2 hx5).1]
    exact div_pos hF54 hF06
  have ha2 : a2 = 1 := by
    unfold k0DK at hDK
    have : oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 = oblX0 x 4 := by linarith
    rw [this] at hmu
    have : (a2 - 1) * oblX0 x 4 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h ha4.ne'
  subst ha2
  have hx2' : x 2 - x 4 = (1 : ℝ) • (x 0 - x 4) + q • (x 3 - x 4) + g • (x 6 - x 4) := by
    rw [hx2]; simp
  have hg : 0 < g := k0fc_coefC F 2 1 q g hx2' (by decide)
  have hd : x 5 - x 2 = g • (x 4 - x 6) := by
    rw [show x 5 - x 2 = (x 5 - x 4) - (x 2 - x 4) by abel, hx5, hx2',
      show x 4 - x 6 = -(x 6 - x 4) by abel]; module
  have hv := k0fc_hv_all (x := x) a1 b1 c1 1 q g 1 q hx1 hx2' hx5
  have ip := k0e43_ipij h3 _ _ _ hv
  generalize ⟪x 0 - x 4, x 0 - x 4⟫ = A at hA ip
  generalize ⟪x 3 - x 4, x 3 - x 4⟫ = B at hB ip
  generalize ⟪x 6 - x 4, x 6 - x 4⟫ = C at hC ip
  have h2 : ⟪F.N 2, x 4 - x 3⟫ = 0 := by
    rw [hb, real_inner_smul_right, F.inner_sub, F.zero 2 0 (by decide), F.zero 2 5 (by decide)]; ring
  have h4 : ⟪F.N 4, x 5 - x 2⟫ = 0 := by
    rw [hd, real_inner_smul_right, F.inner_sub, F.zero 4 4 (by decide), F.zero 4 6 (by decide)]; ring
  have h8 : ⟪F.N 8, x 5 - x 2⟫ = 0 := by
    rw [hd, real_inner_smul_right, F.inner_sub, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring
  have h1 : ⟪F.N 1, x 5 - x 2⟫ < 0 := by
    rw [hd, real_inner_smul_right, F.inner_sub, F.zero 1 6 (by decide)]
    linarith only [mul_pos hg (neg_pos.2 (F.neg 1 4 (by decide))), hg]
  have z0 : ⟪x 0 - x 5, x 5 - x 2⟫ = 0 := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]
  have z3 : ⟪x 3 - x 5, x 5 - x 2⟫ = 0 := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]
  have r06 : 0 < ⟪x 0 - x 6, x 5 - x 2⟫ := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; linarith only [mul_pos hg hC, hg, hC]
  have r36 : 0 < ⟪x 3 - x 6, x 5 - x 2⟫ := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; linarith only [mul_pos hg hC, hg, hC]
  have r05 : 0 < ⟪x 0 - x 5, x 4 - x 3⟫ := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; linarith only [mul_pos hq0 hB, hq0, hB]
  have r53 : 0 < ⟪x 5 - x 3, x 4 - x 3⟫ := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; linarith only [mul_pos (sub_pos.2 hq1) hB, hq1, hB]
  exact lexAny_of_e52 F h2 h4 h8 h1 z0 z3 r06 r36 r05 r53

set_option maxHeartbeats 1000000 in
theorem k0R4_b2_eq1 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht1 : 1 < t) (hs1 : s < 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hb2 : oblX0 x 4 = t * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)) : Gen.LexAny F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5⟩ := k0vb_coords F hc hRA hdec
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  obtain ⟨htq, htp, hq0, hq1, hp0, hp1, hpq, hps, hpS⟩ := k0R4_pq h3 hα hβ hx5 hdec hs ht1 hs1.le
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2'⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  have hmu : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2']; module
  have hmuB := k0vb_mu_B3 F hmu
  have hmut : mu = t := by
    have : (mu - t) * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hB3.ne'
  have hb21 : b2 = 1 := by rw [hb2', hmut]; exact htq
  have hp1' : p < 1 := hps hs1
  have hC : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ :=
    k0fc_pos_inner (sub_ne_zero.mpr (k0fc_ne_of_facet F 1 6 4 (by decide) (by decide)))
  have hv := k0fc_hv_all (x := x) a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have ip := k0e43_ipij h3 _ _ _ hv
  have hv3 : x 3 - x 4 = (0 : ℝ) • (x 0 - x 4) + (1 : ℝ) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by simp
  have l2 := k0fc_f_lin F 1 2 a2 b2 g hx2
  have l2' := k0fc_f_lin F 4 2 a2 b2 g hx2
  have l3' := k0fc_f_lin F 4 3 0 1 0 hv3
  rw [F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at l2
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide), F.zero 4 4 (by decide)] at l2' l3'
  have n4 := F.neg 1 4 (by decide)
  subst hb21
  have h4 : ⟪F.N 4, x 3 - x 2⟫ = 0 := by
    rw [F.inner_sub]; linarith
  have h1 : ⟪F.N 1, x 3 - x 2⟫ < 0 := by
    have l3 := k0fc_f_lin F 1 3 0 1 0 hv3
    rw [F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at l3
    rw [F.inner_sub]
    linarith only [mul_pos (add_pos pa2 pg) (neg_pos.2 n4), l2, pa2, pg, n4]
  generalize ⟪x 0 - x 4, x 0 - x 4⟫ = A at hα ip
  generalize ⟪x 3 - x 4, x 3 - x 4⟫ = B at hβ ip
  generalize ⟪x 6 - x 4, x 6 - x 4⟫ = C at hC ip
  have r05 : 0 < ⟪x 5 - x 0, x 3 - x 2⟫ := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; linarith only [mul_pos (mul_pos hα pa2) (sub_pos.2 hp1'), hα, pa2, hp1']
  have r53 : 0 < ⟪x 3 - x 5, x 3 - x 2⟫ := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; linarith only [mul_pos (mul_pos hα pa2) pp, hα, pa2, pp]
  have r36 : 0 < ⟪x 3 - x 6, x 3 - x 2⟫ := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; linarith only [mul_pos hC pg, hC, pg]
  have r60 : ⟪x 6 - x 0, x 3 - x 2⟫ ≠ 0 ∨ ⟪x 6 - x 0, x 0 - x 3⟫ ≠ 0 := by
    right
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; exact hα.ne'
  exact lexAny_of_e32 F h4 h1 r05 r53 r36 r60

end Minimality.T24.K0fc
