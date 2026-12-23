module

public import Minimality.Type24OffOB1K0R4Edge

/-!
# Type24OffOB1K0R4E36

Edge-view lex letters E36 (view along edge 3-6, levels x6-x3, x0-x3, x2-x6 or x0-x1) lexAny_of_e63p / lexAny_of_e63m and the R4 wiring k0R4_Q2_e63 for s = 1, k0DK < 0, b2 <= 1 under hF0 (facet 0 sign) and the z2 tie condition; the F0 > 0 and tie T0 < 0 residues are not covered.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.LexCell Minimality.T24.ViewGen Minimality.T24.K0fc

namespace Minimality.T24.K0fc

variable {x : Fin 7 → ℝ³}

theorem k0e36_negl (a b d : ℝ³) (h : ⟪a - b, d⟫ < 0) : CmpRel .neg ⟪a, d⟫ ⟪b, d⟫ := by
  rw [inner_sub_left] at h; show ⟪a, d⟫ < ⟪b, d⟫; linarith

theorem k0e36_lexne3 (a b d0 d1 d2 : ℝ³) (h : ⟪a - b, d2⟫ ≠ 0) :
    LexLt3 (⟪a, d0⟫, ⟪a, d1⟫, ⟪a, d2⟫) (⟪b, d0⟫, ⟪b, d1⟫, ⟪b, d2⟫) ∨
      LexLt3 (⟪b, d0⟫, ⟪b, d1⟫, ⟪b, d2⟫) (⟪a, d0⟫, ⟪a, d1⟫, ⟪a, d2⟫) := by
  simp only [inner_sub_left, ne_eq, sub_eq_zero] at h
  unfold LexLt3 LexPos3
  simp only
  by_cases h0 : ⟪a, d0⟫ = ⟪b, d0⟫
  · by_cases h1 : ⟪a, d1⟫ = ⟪b, d1⟫
    · rcases lt_or_gt_of_ne h with h | h
      · left; right; exact ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
      · right; right; exact ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩
    · rcases lt_or_gt_of_ne h1 with h | h
      · left; right; exact ⟨by linarith, Or.inl (by linarith)⟩
      · right; right; exact ⟨by linarith, Or.inl (by linarith)⟩
  · rcases lt_or_gt_of_ne h0 with h | h
    · left; left; linarith
    · right; left; linarith

def k0e36_Lp : Fin 3 → Lev := ![.pair 6 3, .pair 0 3, .pair 2 6]
def k0e36_Lm : Fin 3 → Lev := ![.pair 6 3, .pair 3 0, .pair 0 1]
def k0e36_cp : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def k0e36_cm : ZMod 4 → Fin 7 := ![0, 2, 3, 4]

private theorem k0e36_okp : viewOK k0e36_Lp k0e36_cp {0, 1, 4, 5} {2, 3, 6, 7, 8}
    [(0, 0, .pos), (2, 0, .neg)] [[(0, 4, 0, .zero)], [(0, 4, 1, .pos)], [(6, 4, 0, .pos)]] []
    [[(0, 2)], [(2, 6), (6, 2)]] = true := by
  decide

private theorem k0e36_okm : viewOK k0e36_Lm k0e36_cm {0, 1, 4, 5, 7, 8} {2, 3, 6}
    [(0, 0, .pos), (2, 0, .neg)]
    [[(0, 4, 0, .zero)], [(0, 4, 1, .neg)], [(2, 0, 0, .neg)], [(3, 2, 0, .neg)], [(4, 3, 0, .pos)]] []
    [] = true := by
  decide

private theorem k0e36_lr02 (F : S0xFac 9 s0x_S24 x)
    (r02 : 0 < ⟪x 2 - x 0, x 6 - x 3⟫ ∨ (⟪x 2 - x 0, x 6 - x 3⟫ = 0 ∧ 0 < ⟪x 2 - x 0, x 0 - x 3⟫)) :
    LexRimFacts F k0e36_Lp ![0, 0, 0] [[(0, 2)]] := by
  show LexPos3 (⟪x 2, x 6 - x 3⟫ - ⟪x 0, x 6 - x 3⟫) (⟪x 2, x 0 - x 3⟫ - ⟪x 0, x 0 - x 3⟫) _
  simp only [← inner_sub_left]
  rcases r02 with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, Or.inl h'⟩

private theorem k0e36_lr26 (F : S0xFac 9 s0x_S24 x) :
    LexRimFacts F k0e36_Lp ![0, 0, 0] [[(2, 6), (6, 2)]] := by
  have hne : x 2 - x 6 ≠ 0 := sub_ne_zero_of_ne F (by decide)
  have h := (k0e36_lexne3 (x 2) (x 6) (x 6 - x 3) (x 0 - x 3) (x 2 - x 6)
    (real_inner_self_pos.2 hne).ne')
  exact h

private theorem lexAny_of_e63p (F : S0xFac 9 s0x_S24 x) (h0 : 0 < ⟪F.N 0, x 6 - x 3⟫) (h2 : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (h04 : ⟪x 0 - x 4, x 6 - x 3⟫ = 0) (h04' : 0 < ⟪x 0 - x 4, x 0 - x 3⟫)
    (r02 : 0 < ⟪x 2 - x 0, x 6 - x 3⟫ ∨ (⟪x 2 - x 0, x 6 - x 3⟫ = 0 ∧ 0 < ⟪x 2 - x 0, x 0 - x 3⟫))
    (r64 : 0 < ⟪x 6 - x 4, x 6 - x 3⟫) : Gen.LexAny F :=
  lexAny_of_view F k0e36_Lp ![0, 0, 0] k0e36_cp {0, 1, 4, 5} {2, 3, 6, 7, 8}
    [(0, 0, .pos), (2, 0, .neg)] ⟨h0, h2⟩
    [[(0, 4, 0, .zero)], [(0, 4, 1, .pos)], [(6, 4, 0, .pos)]]
    ⟨k0r4z_zero _ _ _ h04, k0r4z_pos _ _ _ h04', k0r4z_pos _ _ _ r64⟩
    [] trivial [[(0, 2)], [(2, 6), (6, 2)]] ⟨k0e36_lr02 F r02, k0e36_lr26 F⟩ k0e36_okp

private theorem lexAny_of_e63m (F : S0xFac 9 s0x_S24 x) (h0 : 0 < ⟪F.N 0, x 6 - x 3⟫) (h2 : ⟪F.N 2, x 6 - x 3⟫ < 0)
    (h04 : ⟪x 0 - x 4, x 6 - x 3⟫ = 0) (h04' : 0 < ⟪x 0 - x 4, x 0 - x 3⟫)
    (r02 : ⟪x 2 - x 0, x 6 - x 3⟫ < 0) (r23 : ⟪x 3 - x 2, x 6 - x 3⟫ < 0)
    (r34 : 0 < ⟪x 4 - x 3, x 6 - x 3⟫) : Gen.LexAny F := by
  have h04m : ⟪x 0 - x 4, x 3 - x 0⟫ < 0 := by
    have e : x 3 - x 0 = -(x 0 - x 3) := by abel
    rw [e, inner_neg_right]; linarith
  exact lexAny_of_view F k0e36_Lm ![0, 0, 0] k0e36_cm {0, 1, 4, 5, 7, 8} {2, 3, 6}
    [(0, 0, .pos), (2, 0, .neg)] ⟨h0, h2⟩
    [[(0, 4, 0, .zero)], [(0, 4, 1, .neg)], [(2, 0, 0, .neg)], [(3, 2, 0, .neg)], [(4, 3, 0, .pos)]]
    ⟨k0r4z_zero _ _ _ h04, k0e36_negl _ _ _ h04m, k0e36_negl _ _ _ r02, k0e36_negl _ _ _ r23,
      k0r4z_pos _ _ _ r34⟩
    [] trivial [] trivial k0e36_okm

set_option maxHeartbeats 1000000 in
theorem k0R4_Q2_e63 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht1 : 1 < t) (hs1 : s = 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hDK : k0DK x < 0)
    (hb2 : oblX0 x 4 ≤ t * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4))
    (hF0 : ∀ a1 b1 c1 a2 b2 g : ℝ,
      x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4) →
      x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4) →
      (a1 - 1) * (b2 + g) < (a2 - 1) * (b1 + c1))
    (htie : ∀ a2 b2 g : ℝ,
      x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4) →
      ⟪x 6 - x 4, x 6 - x 4⟫ * g ≠ ⟪x 3 - x 4, x 3 - x 4⟫ * b2 ∨
        ⟪x 3 - x 4, x 3 - x 4⟫ * b2 < ⟪x 0 - x 4, x 0 - x 4⟫ * (a2 - 1)) :
    Gen.LexAny F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨a1, b1, c1, a2, b2, g, p, q, hx1, hx2, hx5⟩ := k0vb_coords F hc hRA hdec
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  obtain ⟨htq, htp, hq0, hq1, hp0, hp1, hpq, hps, hpS⟩ := k0R4_pq h3 hα hβ hx5 hdec hs ht1 hs1.le
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2'⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  have hp1' : p = 1 := hpS hs1
  have hmu : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2']; module
  have hDKe := k0_mu_DK F hmu
  have hmuB := k0vb_mu_B3 F hmu
  have hmu1 : 1 < mu := by
    by_contra h; push Not at h
    nlinarith only [hDK, hDKe, mul_nonneg (sub_nonneg.2 h) hB3.le]
  have hmut : mu ≤ t := by
    by_contra h; push Not at h
    nlinarith only [hb2, hmuB, mul_pos (sub_pos.2 h) hB3]
  have ha2' : 1 < a2 := by rw [ha2, hp1']; linarith
  have hb2le : b2 ≤ 1 := by
    rw [hb2']; nlinarith only [htq, mul_le_mul_of_nonneg_right hmut hq0.le]
  have hF0' := hF0 a1 b1 c1 a2 b2 g hx1 hx2
  have ht' := htie a2 b2 g hx2
  have hC : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ :=
    k0fc_pos_inner (sub_ne_zero.mpr (k0fc_ne_of_facet F 1 6 4 (by decide) (by decide)))
  -- facet 0
  obtain ⟨hF04⟩ : Nonempty (0 < b2 * c1 - b1 * g) :=
    ⟨(k0ws_fac F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5).1⟩
  have h0 : 0 < ⟪F.N 0, x 6 - x 3⟫ := by
    have L1 := k0fc_f_lin F 0 1 a1 b1 c1 hx1
    have L2 := k0fc_f_lin F 0 2 a2 b2 g hx2
    rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide)] at L1
    rw [F.zero 0 2 (by decide), F.zero 0 0 (by decide)] at L2
    have n4 := F.neg 0 4 (by decide)
    have e6 : (b2 * c1 - b1 * g) * (F.f 0 (x 6) - F.f 0 (x 4)) =
        (-F.f 0 (x 4)) * (b2 * (1 - a1) + b1 * (a2 - 1)) := by
      linear_combination (-b2) * L1 + b1 * L2
    have e3 : (b2 * c1 - b1 * g) * (F.f 0 (x 3) - F.f 0 (x 4)) =
        F.f 0 (x 4) * (g * (1 - a1) + c1 * (a2 - 1)) := by
      linear_combination g * L1 - c1 * L2
    have key : (b2 * c1 - b1 * g) * (F.f 0 (x 6) - F.f 0 (x 3)) =
        F.f 0 (x 4) * ((a1 - 1) * (b2 + g) - (a2 - 1) * (b1 + c1)) := by
      linear_combination e6 - e3
    rw [F.inner_sub]
    by_contra h; push Not at h
    nlinarith only [key, mul_pos_of_neg_of_neg n4 (sub_neg.2 hF0'), mul_nonneg hF04.le (neg_nonneg.2 h)]
  -- facet 2
  have h2 : ⟪F.N 2, x 6 - x 3⟫ < 0 := by
    have e := congrArg (fun w => ⟪F.N 2, w⟫) hmu
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub, F.inner_sub, F.inner_sub] at e
    rw [F.zero 2 2 (by decide), F.zero 2 5 (by decide)] at e
    have d := congrArg (fun w => ⟪F.N 2, w⟫) hdec
    simp only [inner_add_right, real_inner_smul_right] at d
    rw [F.inner_sub, F.inner_sub, F.inner_sub] at d
    rw [F.zero 2 0 (by decide), F.zero 2 5 (by decide)] at d
    have n4 := F.neg 2 4 (by decide)
    have h34 : F.f 2 (x 3) = F.f 2 (x 4) := by rw [hs1] at d; linarith
    rw [F.inner_sub, h34]
    by_contra h; push Not at h
    nlinarith only [e, mul_nonneg pg.le h, mul_pos (sub_pos.2 hmu1) (neg_pos.2 n4)]
  have hv := k0fc_hv_all (x := x) a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  have ip := k0e43_ipij h3 _ _ _ hv
  subst hp1'
  generalize ⟪x 0 - x 4, x 0 - x 4⟫ = A at hα ip ht'
  generalize ⟪x 3 - x 4, x 3 - x 4⟫ = B at hβ ip ht'
  generalize ⟪x 6 - x 4, x 6 - x 4⟫ = C at hC ip ht'
  have h04 : ⟪x 0 - x 4, x 6 - x 3⟫ = 0 := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]
  have h04' : 0 < ⟪x 0 - x 4, x 0 - x 3⟫ := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; linarith
  have z2 : ⟪x 2 - x 0, x 6 - x 3⟫ = C * g - B * b2 := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  have t2 : ⟪x 2 - x 0, x 0 - x 3⟫ = A * (a2 - 1) - B * b2 := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
  rcases lt_trichotomy (C * g) (B * b2) with hl | he | hgt
  · apply lexAny_of_e63m F h0 h2 h04 h04'
    · rw [z2]; linarith
    · rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]
      nlinarith only [mul_nonneg hβ.le (sub_nonneg.2 hb2le), mul_pos hC pg]
    · rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; linarith
  · have hT : B * b2 < A * (a2 - 1) := by
      rcases ht' with h | h
      · exact absurd he h
      · exact h
    apply lexAny_of_e63p F h0 h2 h04 h04'
    · right; exact ⟨by rw [z2]; linarith, by rw [t2]; linarith⟩
    · rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; linarith
  · apply lexAny_of_e63p F h0 h2 h04 h04'
    · left; rw [z2]; linarith
    · rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; linarith

end Minimality.T24.K0fc
