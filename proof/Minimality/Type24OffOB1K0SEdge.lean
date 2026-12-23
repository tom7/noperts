module

public import Minimality.Type24ViewGen
public import Minimality.Type24OffOB1K0G1Window

/-!
# Type24OffOB1K0SEdge

K0 stratum S = {s = 1, DK = 0} (type 24 off OB1): metric-free edge-view lex letters. View (x4 - x3, x0 - x6, x0 - x6); letter A (facet 5 up, cycle 2 5 3 4 6) and letter B (facet 5 down or edge-on, cycle 1 2 5 3 4 6) via lexAny_of_view; k0S_e43 splits on the sign of <N5, x4 - x3> and derives all facts in the K0 frame (needs 0 < t < 1, i.e. q = 1/t > 1; the R4 side t > 1 is not covered). DK = 0 gives mu = 1 through mu k0c2 = a4.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.OSpec Minimality.LexCell Minimality.T24.ViewGen

namespace Minimality.T24.K0fc

variable {x : Fin 7 → ℝ³}

def k0e43_L : Fin 3 → Lev := ![.pair 4 3, .pair 0 6, .pair 0 6]
def k0e43_cA : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
def k0e43_cB : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]

private theorem k0e43_okA : viewOK k0e43_L k0e43_cA {0, 1, 2, 3, 4, 5} {6, 7, 8}
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .zero), (5, 0, .pos)]
    [[(5, 3, 0, .neg)], [(4, 6, 0, .zero)], [(4, 6, 1, .pos)], [(6, 2, 0, .pos)]] [] [[(2, 5)]] = true := by
  decide

private theorem k0e43_okB : viewOK k0e43_L k0e43_cB {0, 1, 2, 3, 4} {5, 6, 7, 8}
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .zero)]
    [[(5, 3, 0, .neg)], [(4, 6, 0, .zero)], [(4, 6, 1, .pos)], [(6, 1, 0, .pos)], [(1, 2, 0, .pos)]]
    [(5, false)] [[(2, 5)]] = true := by
  decide

private theorem k0e43_lr25 (F : S0xFac 9 s0x_S24 x)
    (r25 : 0 < ⟪x 5 - x 2, x 4 - x 3⟫ ∨ (⟪x 5 - x 2, x 4 - x 3⟫ = 0 ∧ 0 < ⟪x 5 - x 2, x 0 - x 6⟫)) :
    LexRimFacts F k0e43_L ![0, 0, 0] [[(2, 5)]] := by
  show LexPos3 (⟪x 5, x 4 - x 3⟫ - ⟪x 2, x 4 - x 3⟫) (⟪x 5, x 0 - x 6⟫ - ⟪x 2, x 0 - x 6⟫)
    (⟪x 5, x 0 - x 6⟫ - ⟪x 2, x 0 - x 6⟫)
  simp only [← inner_sub_left]
  rcases r25 with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, Or.inl h'⟩

private theorem k0e43_rf53 (F : S0xFac 9 s0x_S24 x) (r53 : 0 < ⟪x 3 - x 5, x 4 - x 3⟫) :
    CmpRel .neg ⟪x 5, (k0e43_L 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫
      ⟪x 3, (k0e43_L 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ := by
  show ⟪x 5, x 4 - x 3⟫ < ⟪x 3, x 4 - x 3⟫
  rw [inner_sub_left] at r53; linarith

private theorem k0e43_rf64 (F : S0xFac 9 s0x_S24 x) (r64 : ⟪x 4 - x 6, x 4 - x 3⟫ = 0) :
    CmpRel .zero ⟪x 4, (k0e43_L 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫
      ⟪x 6, (k0e43_L 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ := by
  show ⟪x 4, x 4 - x 3⟫ = ⟪x 6, x 4 - x 3⟫
  rw [inner_sub_left] at r64; linarith

private theorem k0e43_rf64' (F : S0xFac 9 s0x_S24 x) (r64' : 0 < ⟪x 4 - x 6, x 0 - x 6⟫) :
    CmpRel .pos ⟪x 4, (k0e43_L 1).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 1)⟫
      ⟪x 6, (k0e43_L 1).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 1)⟫ := by
  show ⟪x 6, x 0 - x 6⟫ < ⟪x 4, x 0 - x 6⟫
  rw [inner_sub_left] at r64'; linarith

private theorem k0e43_rfp (F : S0xFac 9 s0x_S24 x) (a b : Fin 7) (r : 0 < ⟪x a - x b, x 4 - x 3⟫) :
    CmpRel .pos ⟪x a, (k0e43_L 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫
      ⟪x b, (k0e43_L 0).vec F ((![0, 0, 0] : Fin 3 → ℝ³) 0)⟫ := by
  show ⟪x b, x 4 - x 3⟫ < ⟪x a, x 4 - x 3⟫
  rw [inner_sub_left] at r; linarith

private theorem lexAny_of_e43A (F : S0xFac 9 s0x_S24 x) (h0 : 0 < ⟪F.N 0, x 4 - x 3⟫) (h1 : 0 < ⟪F.N 1, x 4 - x 3⟫)
    (h2 : ⟪F.N 2, x 4 - x 3⟫ = 0) (h5 : 0 < ⟪F.N 5, x 4 - x 3⟫)
    (r25 : 0 < ⟪x 5 - x 2, x 4 - x 3⟫ ∨ (⟪x 5 - x 2, x 4 - x 3⟫ = 0 ∧ 0 < ⟪x 5 - x 2, x 0 - x 6⟫))
    (r53 : 0 < ⟪x 3 - x 5, x 4 - x 3⟫) (r64 : ⟪x 4 - x 6, x 4 - x 3⟫ = 0) (r64' : 0 < ⟪x 4 - x 6, x 0 - x 6⟫)
    (r26 : 0 < ⟪x 6 - x 2, x 4 - x 3⟫) : Gen.LexAny F :=
  lexAny_of_view F k0e43_L ![0, 0, 0] k0e43_cA {0, 1, 2, 3, 4, 5} {6, 7, 8}
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .zero), (5, 0, .pos)] ⟨h0, h1, h2, h5⟩
    [[(5, 3, 0, .neg)], [(4, 6, 0, .zero)], [(4, 6, 1, .pos)], [(6, 2, 0, .pos)]]
    ⟨k0e43_rf53 F r53, k0e43_rf64 F r64, k0e43_rf64' F r64', k0e43_rfp F 6 2 r26⟩
    [] trivial [[(2, 5)]] (k0e43_lr25 F r25) k0e43_okA

private theorem k0e43_lf5 (F : S0xFac 9 s0x_S24 x) (h5 : ⟪F.N 5, x 4 - x 3⟫ ≤ 0) :
    LexFacFacts F k0e43_L ![0, 0, 0] [(5, false)] := by
  show LexPos3 (-⟪F.N 5, x 4 - x 3⟫) (-⟪F.N 5, x 0 - x 6⟫) (-⟪F.N 5, x 0 - x 6⟫)
  have e : ⟪F.N 5, x 0 - x 6⟫ = F.f 5 (x 0) - F.f 5 (x 6) := F.inner_sub 5 0 6
  have a := F.neg 5 0 (by decide)
  have b := F.zero 5 6 (by decide)
  rcases h5.lt_or_eq with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, Or.inl (by rw [e, b]; linarith)⟩

private theorem lexAny_of_e43B (F : S0xFac 9 s0x_S24 x) (h0 : 0 < ⟪F.N 0, x 4 - x 3⟫) (h1 : 0 < ⟪F.N 1, x 4 - x 3⟫)
    (h2 : ⟪F.N 2, x 4 - x 3⟫ = 0) (h5' : ⟪F.N 5, x 4 - x 3⟫ ≤ 0)
    (r25 : 0 < ⟪x 5 - x 2, x 4 - x 3⟫ ∨ (⟪x 5 - x 2, x 4 - x 3⟫ = 0 ∧ 0 < ⟪x 5 - x 2, x 0 - x 6⟫))
    (r53 : 0 < ⟪x 3 - x 5, x 4 - x 3⟫) (r64 : ⟪x 4 - x 6, x 4 - x 3⟫ = 0) (r64' : 0 < ⟪x 4 - x 6, x 0 - x 6⟫)
    (r16 : 0 < ⟪x 6 - x 1, x 4 - x 3⟫) (r12 : 0 < ⟪x 1 - x 2, x 4 - x 3⟫) : Gen.LexAny F :=
  lexAny_of_view F k0e43_L ![0, 0, 0] k0e43_cB {0, 1, 2, 3, 4} {5, 6, 7, 8}
    [(0, 0, .pos), (1, 0, .pos), (2, 0, .zero)] ⟨h0, h1, h2⟩
    [[(5, 3, 0, .neg)], [(4, 6, 0, .zero)], [(4, 6, 1, .pos)], [(6, 1, 0, .pos)], [(1, 2, 0, .pos)]]
    ⟨k0e43_rf53 F r53, k0e43_rf64 F r64, k0e43_rf64' F r64', k0e43_rfp F 6 1 r16, k0e43_rfp F 1 2 r12⟩
    [(5, false)] (k0e43_lf5 F h5') [[(2, 5)]] (k0e43_lr25 F r25) k0e43_okB


/-! ## The K0 frame on `s = 1` -/

theorem k0e43_rep (e0 e3 e6 y : ℝ³) (h03 : ⟪e0, e3⟫ = 0) (h06 : ⟪e0, e6⟫ = 0) (h36 : ⟪e3, e6⟫ = 0)
    (hA : 0 < ⟪e0, e0⟫) (hB : 0 < ⟪e3, e3⟫) (hC : 0 < ⟪e6, e6⟫) (hD : det3 e0 e3 e6 ≠ 0) :
    ∃ a b c : ℝ, y = a • e0 + b • e3 + c • e6 := by
  refine ⟨⟪y, e0⟫ / ⟪e0, e0⟫, ⟪y, e3⟫ / ⟪e3, e3⟫, ⟪y, e6⟫ / ⟪e6, e6⟫, ?_⟩
  have h30 : ⟪e3, e0⟫ = 0 := by rw [real_inner_comm]; exact h03
  have h60 : ⟪e6, e0⟫ = 0 := by rw [real_inner_comm]; exact h06
  have h63 : ⟪e6, e3⟫ = 0 := by rw [real_inner_comm]; exact h36
  set r := y - (⟪y, e0⟫ / ⟪e0, e0⟫) • e0 - (⟪y, e3⟫ / ⟪e3, e3⟫) • e3 - (⟪y, e6⟫ / ⟪e6, e6⟫) • e6 with hr
  have r0 : ⟪r, e0⟫ = 0 := by
    rw [hr]; simp only [inner_sub_left, real_inner_smul_left, h30, h60]; field_simp; ring
  have r3 : ⟪r, e3⟫ = 0 := by
    rw [hr]; simp only [inner_sub_left, real_inner_smul_left, h03, h63]; field_simp; ring
  have r6 : ⟪r, e6⟫ = 0 := by
    rw [hr]; simp only [inner_sub_left, real_inner_smul_left, h06, h36]; field_simp; ring
  have h := k0fc_sum_expand r r e0 e3 e6
  rw [r0, r3, r6] at h
  simp only [zero_mul, add_zero] at h
  have hr0 : ⟪r, r⟫ = 0 := by
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hD
    · exact h
  have : r = 0 := inner_self_eq_zero.1 hr0
  have e : y = r + (⟪y, e0⟫ / ⟪e0, e0⟫) • e0 + (⟪y, e3⟫ / ⟪e3, e3⟫) • e3 + (⟪y, e6⟫ / ⟪e6, e6⟫) • e6 := by
    rw [hr]; abel
  rw [this, zero_add] at e
  exact e

theorem k0e43_ipij {x : Fin 7 → ℝ³} (h3 : K0Orth3 x) (cA cB cC : Fin 7 → ℝ)
    (hv : ∀ i, x i - x 4 = cA i • (x 0 - x 4) + cB i • (x 3 - x 4) + cC i • (x 6 - x 4)) (i j k l : Fin 7) :
    ⟪x i - x j, x k - x l⟫ = (cA i - cA j) * (cA k - cA l) * ⟪x 0 - x 4, x 0 - x 4⟫ +
      (cB i - cB j) * (cB k - cB l) * ⟪x 3 - x 4, x 3 - x 4⟫ + (cC i - cC j) * (cC k - cC l) * ⟪x 6 - x 4, x 6 - x 4⟫ := by
  obtain ⟨h03, h06, h36⟩ := h3
  have h30 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h03
  have h60 : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h06
  have h63 : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h36
  have key : ∀ q p : Fin 7, x q - x p = (cA q - cA p) • (x 0 - x 4) + (cB q - cB p) • (x 3 - x 4)
      + (cC q - cC p) • (x 6 - x 4) := by
    intro q p
    rw [show x q - x p = (x q - x 4) - (x p - x 4) by abel, hv q, hv p]
    module
  rw [key i j, key k l]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h03, h06, h36, h30,
    h60, h63]
  ring

private theorem k0e43_obl2 {x : Fin 7 → ℝ³} (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0)
    (a1 b1 c1 a2 b2 g : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + b2 • (x 3 - x 4) + g • (x 6 - x 4))
    (v : Fin 7) (A B C : ℝ)
    (hv : x v - x 4 = A • (x 0 - x 4) + B • (x 3 - x 4) + C • (x 6 - x 4)) :
    oblX2 x v = k0ws_cd (1 - a1) (-b1) (-c1) (A - a1) (B - b1) (C - c1) (-a1) (-b1) (1 - c1) /
        k0ws_cd (1 - a1) (-b1) (-c1) (a2 - a1) (b2 - b1) (g - c1) (-a1) (-b1) (1 - c1) := by
  have hvx : x v - x 1 = (A - a1) • (x 0 - x 4) + (B - b1) • (x 3 - x 4) + (C - c1) • (x 6 - x 4) := by
    rw [show x v - x 1 = (x v - x 4) - (x 1 - x 4) by abel, hv, hx1]; module
  have h2 : x 2 - x 1 = (a2 - a1) • (x 0 - x 4) + (b2 - b1) • (x 3 - x 4) + (g - c1) • (x 6 - x 4) := by
    rw [show x 2 - x 1 = (x 2 - x 4) - (x 1 - x 4) by abel, hx2, hx1]; module
  have h6 : x 6 - x 1 = (-a1) • (x 0 - x 4) + (-b1) • (x 3 - x 4) + (1 - c1) • (x 6 - x 4) := by
    rw [show x 6 - x 1 = (x 6 - x 4) - (x 1 - x 4) by abel, hx1]; module
  have h0 : x 0 - x 1 = (1 - a1) • (x 0 - x 4) + (-b1) • (x 3 - x 4) + (-c1) • (x 6 - x 4) := by
    rw [show x 0 - x 1 = (x 0 - x 4) - (x 1 - x 4) by abel, hx1]; module
  simp only [oblX2, det24, k0ws_vol3]
  rw [hvx, h2, h6, h0, k0ws_det3_coord, k0ws_det3_coord, mul_div_mul_left _ _ hD]

/-- `mu k0c2 = a4` for `x2 - x4 = mu (x5 - x4) + g e6` (the K0 frame, `p = 1`). -/
theorem k0e43_mu {x : Fin 7 → ℝ³} (hD : det3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ≠ 0)
    (a1 b1 c1 a2 q g : ℝ)
    (hx1 : x 1 - x 4 = a1 • (x 0 - x 4) + b1 • (x 3 - x 4) + c1 • (x 6 - x 4))
    (hx2 : x 2 - x 4 = a2 • (x 0 - x 4) + (q * a2) • (x 3 - x 4) + g • (x 6 - x 4))
    (hx5 : x 5 - x 4 = (1 : ℝ) • (x 0 - x 4) + q • (x 3 - x 4))
    (hden : 0 < a1 * (q * a2) - a2 * b1 - b1 * g + b1 + (q * a2) * c1 - q * a2) :
    a2 * (oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) = oblX0 x 4 := by
  have v4 := k0ws_obl_gen hD a1 b1 c1 a2 (q * a2) g hx1 hx2 4 0 0 0 (by simp)
  have v5 := k0ws_obl_gen hD a1 b1 c1 a2 (q * a2) g hx1 hx2 5 1 q 0 (by rw [hx5]; simp)
  have w4 := k0e43_obl2 hD a1 b1 c1 a2 (q * a2) g hx1 hx2 4 0 0 0 (by simp)
  have w5 := k0e43_obl2 hD a1 b1 c1 a2 (q * a2) g hx1 hx2 5 1 q 0 (by rw [hx5]; simp)
  rw [v4.1, v5.1, w4, w5]
  have hd : k0ws_cd (1 - a1) (-b1) (-c1) (a2 - a1) (q * a2 - b1) (g - c1) (-a1) (-b1) (1 - c1) ≠ 0 := by
    have : k0ws_cd (1 - a1) (-b1) (-c1) (a2 - a1) (q * a2 - b1) (g - c1) (-a1) (-b1) (1 - c1) =
        -(a1 * (q * a2) - a2 * b1 - b1 * g + b1 + (q * a2) * c1 - q * a2) := by unfold k0ws_cd; ring
    rw [this]; exact (neg_ne_zero.2 hden.ne')
  obtain ⟨Dn, hDn⟩ : ∃ Dn : ℝ, Dn = k0ws_cd (1 - a1) (-b1) (-c1) (a2 - a1) (q * a2 - b1) (g - c1) (-a1) (-b1)
    (1 - c1) := ⟨_, rfl⟩
  rw [← hDn] at hd ⊢
  field_simp
  rw [hDn]
  unfold k0ws_cd
  ring

theorem k0e43_hb {x : Fin 7 → ℝ³} {t : ℝ} (hdec : x 3 - x 0 = (x 4 - x 0) + t • (x 5 - x 0)) :
    x 4 - x 3 = t • (x 0 - x 5) := by
  rw [show x 4 - x 3 = (x 4 - x 0) - (x 3 - x 0) by abel, hdec]; module

theorem k0e43_hx5 {x : Fin 7 → ℝ³} {t : ℝ} (ht : 0 < t) (hdec : x 3 - x 0 = (x 4 - x 0) + t • (x 5 - x 0)) :
    x 5 - x 4 = (1 : ℝ) • (x 0 - x 4) + t⁻¹ • (x 3 - x 4) := by
  have h : x 3 - x 4 = t • (x 5 - x 4) - t • (x 0 - x 4) := by
    have e : x 3 - x 4 = (x 3 - x 0) + (x 0 - x 4) := by abel
    rw [e, hdec]
    have e5 : x 5 - x 0 = (x 5 - x 4) - (x 0 - x 4) := by abel
    have e4 : x 4 - x 0 = -(x 0 - x 4) := by abel
    rw [e5, e4]; module
  have e2 : t⁻¹ • (t • (x 5 - x 4) - t • (x 0 - x 4)) = (x 5 - x 4) - (x 0 - x 4) := by
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, one_smul]
  rw [h, e2]
  module

set_option maxHeartbeats 800000 in
theorem k0S_e43 (F : S0xFac 9 s0x_S24 x) (h3 : K0Orth3 x) {t : ℝ}
    (hdec : x 3 - x 0 = (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (ht1 : t < 1)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hDK : k0DK x = 0) : Gen.LexAny F := by
  obtain ⟨hA, hB, hD⟩ := k0fc_frame_facts F h3
  have hC : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ :=
    k0fc_pos_inner (sub_ne_zero.mpr (k0fc_ne_of_facet F 1 6 4 (by decide) (by decide)))
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = t⁻¹ := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact inv_pos.2 ht
  have hq1 : 1 < q := by rw [hq]; exact (one_lt_inv₀ ht).2 ht1
  have hx5 : x 5 - x 4 = (1 : ℝ) • (x 0 - x 4) + q • (x 3 - x 4) := by rw [hq]; exact k0e43_hx5 ht hdec
  have hb := k0e43_hb hdec
  obtain ⟨a1, b1, c1, hx1⟩ := k0e43_rep _ _ _ (x 1 - x 4) h3.1 h3.2.1 h3.2.2 hA hB hC hD
  obtain ⟨a2, b2, g, hx2⟩ := k0e43_rep _ _ _ (x 2 - x 4) h3.1 h3.2.1 h3.2.2 hA hB hC hD
  -- b2 = q a2 from kJ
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
  have hx5' : x 5 - x 4 = (1 : ℝ) • (x 0 - x 4) + q • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by
    rw [hx5]; simp
  obtain ⟨hF04, hF06, hF03, hF13, hF54, hF71, hF66⟩ := k0ws_fac F a1 b1 c1 a2 (q * a2) g 1 q hx1 hx2 hx5
  -- a2 = 1 from DK = 0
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
  have hb1 : 0 < b1 := k0fc_coefB F 1 a1 b1 c1 hx1 (by decide)
  -- a1 < 1 (facet 2)
  have ha1 : a1 < 1 := by
    have L5 := k0fc_f_lin F 2 5 1 q 0 hx5'
    have L2 := k0fc_f_lin F 2 2 1 q g hx2'
    have L1 := k0fc_f_lin F 2 1 a1 b1 c1 hx1
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide)] at L5
    rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at L2
    rw [F.zero 2 0 (by decide)] at L1
    have e3 : F.f 2 (x 3) = F.f 2 (x 4) := by
      have : q * (F.f 2 (x 3) - F.f 2 (x 4)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hq0.ne'
      · linarith
    have e6 : F.f 2 (x 6) = F.f 2 (x 4) := by
      have : g * (F.f 2 (x 6) - F.f 2 (x 4)) = 0 := by
        have : q * (F.f 2 (x 3) - F.f 2 (x 4)) = 0 := by rw [e3]; ring
        linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hg.ne'
      · linarith
    rw [e3, e6] at L1
    have n1 := F.neg 2 1 (by decide)
    have n4 := F.neg 2 4 (by decide)
    nlinarith only [L1, n1, n4]
  have hbq : b1 < q := by nlinarith only [hF54, ha1, hq1]
  -- the frame coordinates
  have hv := k0fc_hv_all (x := x) a1 b1 c1 1 q g 1 q hx1 hx2' hx5
  have ip := k0e43_ipij h3 _ _ _ hv
  generalize ⟪x 0 - x 4, x 0 - x 4⟫ = A at hA ip
  generalize ⟪x 3 - x 4, x 3 - x 4⟫ = B at hB ip
  generalize ⟪x 6 - x 4, x 6 - x 4⟫ = C at hC ip
  -- facets
  have h0 : 0 < ⟪F.N 0, x 4 - x 3⟫ := by
    rw [hb, real_inner_smul_right, F.inner_sub, F.zero 0 0 (by decide)]
    have := F.neg 0 5 (by decide)
    exact mul_pos ht (by linarith)
  have h1 : 0 < ⟪F.N 1, x 4 - x 3⟫ := by
    rw [hb, real_inner_smul_right, F.inner_sub, F.zero 1 0 (by decide)]
    have := F.neg 1 5 (by decide)
    exact mul_pos ht (by linarith)
  have h2 : ⟪F.N 2, x 4 - x 3⟫ = 0 := by
    rw [hb, real_inner_smul_right, F.inner_sub, F.zero 2 0 (by decide), F.zero 2 5 (by decide)]; ring
  -- rim
  have r53 : 0 < ⟪x 3 - x 5, x 4 - x 3⟫ := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; nlinarith only [mul_pos (sub_pos.2 hq1) hB]
  have r64 : ⟪x 4 - x 6, x 4 - x 3⟫ = 0 := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]
  have r64' : 0 < ⟪x 4 - x 6, x 0 - x 6⟫ := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; nlinarith only [hC]
  have r26 : 0 < ⟪x 6 - x 2, x 4 - x 3⟫ := by
    rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; nlinarith only [mul_pos hq0 hB]
  have r25 : 0 < ⟪x 5 - x 2, x 4 - x 3⟫ ∨ (⟪x 5 - x 2, x 4 - x 3⟫ = 0 ∧ 0 < ⟪x 5 - x 2, x 0 - x 6⟫) := by
    right
    constructor
    · rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]
    · rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; nlinarith only [mul_pos hg hC]
  by_cases hc : 0 < ⟪F.N 5, x 4 - x 3⟫
  · exact lexAny_of_e43A F h0 h1 h2 hc r25 r53 r64 r64' r26
  · have r16 : 0 < ⟪x 6 - x 1, x 4 - x 3⟫ := by
      rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; nlinarith only [mul_pos hb1 hB]
    have r12 : 0 < ⟪x 1 - x 2, x 4 - x 3⟫ := by
      rw [ip]; simp [k0fc_cA, k0fc_cB, k0fc_cC]; nlinarith only [mul_pos (sub_pos.2 hbq) hB]
    exact lexAny_of_e43B F h0 h1 h2 (not_lt.1 hc) r25 r53 r64 r64' r16 r12

end Minimality.T24.K0fc
