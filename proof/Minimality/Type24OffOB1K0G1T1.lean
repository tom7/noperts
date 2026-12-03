module

public import Minimality.Type24OffOB1K0TieWrap

/-!
# Type24OffOB1K0G1T1

G1 g = 1 letter L26- (levels x2-x6, x4-x6, x0-x1; silhouette 0 1 2 3 4) lexAny_of_e26m and the frame theorem k0G1_P01neg: P01 < 0 closes the G1 g = 1 residue with no hoff / tie hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.LexCell Minimality.T24.ViewGen Minimality.T24.K0fc
namespace Minimality.T24.K0fc

def k0t1_L26 : Fin 3 → Lev := ![.pair 2 6, .pair 4 6, .pair 0 1]

def k0t1_ff26 : List FacFact := [(3, 0, .zero), (5, 0, .zero), (7, 0, .zero), (3, 1, .pos), (5, 1, .neg), (7, 1, .neg)]

theorem k0t1_ok26_n : viewOK k0t1_L26 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} k0t1_ff26
    [[(1, 0, 0, .pos)], [(2, 1, 0, .neg)], [(3, 2, 0, .neg)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] [] [] = true := by decide
theorem k0t1_ok26_p : viewOK k0t1_L26 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} k0t1_ff26
    [[(1, 0, 0, .pos)], [(2, 1, 0, .pos)], [(3, 2, 0, .neg)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] [] [] = true := by decide
theorem k0t1_ok26_u : viewOK k0t1_L26 k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} k0t1_ff26
    [[(1, 0, 0, .pos)], [(3, 2, 0, .neg)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]] [] [] = true := by decide

variable {x : Fin 7 → ℝ³}

theorem lexAny_of_e26m (F : S0xFac 9 s0x_S24 x) (h3 : ⟪F.N 3, x 2 - x 6⟫ = 0) (h5 : ⟪F.N 5, x 2 - x 6⟫ = 0)
    (h7 : ⟪F.N 7, x 2 - x 6⟫ = 0) (h3' : 0 < ⟪F.N 3, x 4 - x 6⟫) (h5' : ⟪F.N 5, x 4 - x 6⟫ < 0)
    (h7' : ⟪F.N 7, x 4 - x 6⟫ < 0)
    (r01 : 0 < ⟪x 1 - x 0, x 2 - x 6⟫) (r23 : ⟪x 3 - x 2, x 2 - x 6⟫ < 0)
    (r34 : ⟪x 4 - x 3, x 2 - x 6⟫ < 0) (r40 : 0 < ⟪x 0 - x 4, x 2 - x 6⟫) : Gen.LexAny F :=
  lexAny_of_view F k0t1_L26 ![0, 0, 0] k0tl_c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} k0t1_ff26
    ⟨h3, h5, h7, h3', h5', h7'⟩
    [[(1, 0, 0, .pos)], [(3, 2, 0, .neg)], [(4, 3, 0, .neg)], [(0, 4, 0, .pos)]]
    ⟨k0r4z_pos _ _ _ r01, k0e36_negl _ _ _ r23, k0e36_negl _ _ _ r34, k0r4z_pos _ _ _ r40⟩
    [] trivial [] trivial k0t1_ok26_u

set_option maxHeartbeats 2000000 in
theorem k0G1_P01neg (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1) (hs1 : s ≤ 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hDK : k0DK x ≤ 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hg : vmGa x = 1)
    (a1 b1 c1 a2 b2 g p q : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = p • (x 0 - x 4) + q • (x 3 - x 4))
    (hP : vmA x * p * (1 - a1) - vmB x * b1 * q < 0) : Gen.LexAny F := by
  have h3 := k0Orth3_of_frame hc hRA hdec
  obtain ⟨hα, hβ, hD⟩ := k0fc_frame_facts F h3
  obtain ⟨hAp, hBp, hCp⟩ := vm_ABC_pos F
  obtain ⟨hq1, hp1, hpq⟩ := k0ws_pq h3 hα hβ hx5 hdec hs ht ht1 hs1
  obtain ⟨pa1, pb1, pc1, pa2, pb2, pg, pp, pq'⟩ := k0vb_pos F a1 b1 c1 a2 b2 g p q hx1 hx2 hx5
  obtain ⟨mu, ha2, hb2⟩ := k0vb_mu_of_kJ F h3 a2 b2 g p q hx2 hx5 pp hkJ
  obtain ⟨hGa, hBe⟩ := k0vb_vm F h3 a2 b2 g hx2
  have hg1 : g = 1 := by rw [← hGa]; exact hg
  have h2 : x 2 - x 4 = mu • (x 5 - x 4) + (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2, hg1]; module
  have hmu' : x 2 - x 4 = mu • (x 5 - x 4) + g • (x 6 - x 4) := by
    rw [hx2, hx5, ha2, hb2]; module
  have hx2' : x 2 - x 4 = (mu * p) • (x 0 - x 4) + (mu * q) • (x 3 - x 4) + (1 : ℝ) • (x 6 - x 4) := by
    rw [hx2, ha2, hb2, hg1]
  have hDKe := k0_mu_DK F hmu'
  have hmu1 : 1 ≤ mu := by
    by_contra h; push Not at h
    nlinarith [mul_pos (sub_pos.2 h) hB3]
  obtain ⟨ha1, hb1, hc1, hp, hq, hmu0, -, -, -, -, -, -, -, -, -⟩ := k0g1f_facts F hx1 hx5 h2
  have hmq : 1 < mu * q := by nlinarith
  have e26 : x 2 - x 6 = mu • (x 5 - x 4) := by
    have : x 2 - x 6 = (x 2 - x 4) - (x 6 - x 4) := by abel
    rw [this, h2]; abel
  have f3 : ⟪F.N 3, x 2 - x 6⟫ = 0 := by
    rw [e26, inner_smul_right, F.inner_sub, F.zero 3 5 (by decide), F.zero 3 4 (by decide)]; ring
  have f5 : ⟪F.N 5, x 2 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 6 (by decide)]; ring
  have f7 : ⟪F.N 7, x 2 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]; ring
  have g3 : 0 < ⟪F.N 3, x 4 - x 6⟫ := by
    rw [F.inner_sub, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have g5 : ⟪F.N 5, x 4 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 5 6 (by decide)]; linarith [F.neg 5 4 (by decide)]
  have g7 : ⟪F.N 7, x 4 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 7 6 (by decide)]; linarith [F.neg 7 4 (by decide)]
  have ip := k0wl_ip h3 a1 b1 c1 (mu * p) (mu * q) 1 p q hx1 hx2' hx5
  simp only [vmA, vmB, vmC] at hP hAp hBp hCp
  generalize ⟪x 0 - x 4, x 0 - x 4⟫ = A at hAp hP ip
  generalize ⟪x 3 - x 4, x 3 - x 4⟫ = B at hBp hP ip
  generalize ⟪x 6 - x 4, x 6 - x 4⟫ = C at hCp ip
  have r01 : 0 < ⟪x 1 - x 0, x 2 - x 6⟫ := by
    have v : ⟪x 1 - x 0, x 2 - x 6⟫ =
        A * (a1 - 1) * (mu * p) + B * b1 * (mu * q) + C * c1 * 0 := by
      rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
    rw [v]; nlinarith [mul_pos hmu0 (neg_pos.2 hP)]
  have r23 : ⟪x 3 - x 2, x 2 - x 6⟫ < 0 := by
    have v : ⟪x 3 - x 2, x 2 - x 6⟫ =
        A * (-(mu * p)) * (mu * p) + B * (1 - mu * q) * (mu * q) + C * 0 * 0 := by
      rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
    rw [v]
    nlinarith [mul_pos (mul_pos hAp (mul_pos hmu0 hp)) (mul_pos hmu0 hp),
      mul_pos (mul_pos hBp (mul_pos hmu0 hq)) (sub_pos.2 hmq)]
  have r34 : ⟪x 4 - x 3, x 2 - x 6⟫ < 0 := by
    have v : ⟪x 4 - x 3, x 2 - x 6⟫ = B * (-1) * (mu * q) := by
      rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
    rw [v]; nlinarith [mul_pos hBp (mul_pos hmu0 hq)]
  have r40 : 0 < ⟪x 0 - x 4, x 2 - x 6⟫ := by
    have v : ⟪x 0 - x 4, x 2 - x 6⟫ = A * (mu * p) := by
      rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; ring
    rw [v]; exact mul_pos hAp (mul_pos hmu0 hp)
  exact lexAny_of_e26m F f3 f5 f7 g3 g5 g7 r01 r23 r34 r40

end Minimality.T24.K0fc
