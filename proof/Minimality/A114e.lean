module

public import Minimality.A92
public import Minimality.A101
public import Minimality.A114a

@[expose] public section

set_option autoImplicit false

namespace Minimality.A114e

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83
open Minimality.A101

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- oblique coordinates of `x4` in the `sdOf` data (A114 (4)) -/
theorem obl4_114e (c : Ctx2b101b x F s t) :
    oblX0 x 4 = 1 - WallEdges.F4 x * (enV4 x - pp x) ∧
    oblX2 x 4 = WallEdges.F4 x * (WallEdges.mm x - enKa x) ∧
    oblX6 x 4 = WallEdges.F4 x * (WallEdges.hh x + enRR x) := by
  have W := A54.wd_of A54.psiPos c.N
  have T := Minimality.T24.M4.type24OfFac F
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hp0 : 0 < pp x := T.X0_pos (v := 3) (by decide)
  have hm := WallEdges.mm_pos F W.H.hO W.H.hR
  have hhp := W.H.hhp
  have hZ : 0 < pp x + WallEdges.mm x + WallEdges.hh x := by unfold pp at hp0 ⊢; linarith
  have eV : WallEdges.F4 x * enV4 x = 1 - WallEdges.L4 x := by unfold enV4; field_simp
  have hκe : WallEdges.F4 x * enKa x = WallEdges.K4 x := by unfold enKa; field_simp
  have hF4Z : WallEdges.F4 x * (pp x + WallEdges.mm x + WallEdges.hh x) =
      oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := by
    unfold WallEdges.F4 pp; unfold pp at hZ; field_simp
  have hA : oblX0 x 4 = WallEdges.L4 x + pp x * WallEdges.F4 x := by
    unfold WallEdges.L4 pp; ring
  have hbb : oblX2 x 4 = WallEdges.F4 x * WallEdges.mm x - WallEdges.K4 x := by unfold WallEdges.K4; ring
  have hc4 : oblX6 x 4 = WallEdges.F4 x * (WallEdges.hh x + enRR x) := by
    have : enRR x = enV4 x + enKa x := rfl
    rw [this]; linarith [hF4Z, hbb, hA, eV, hκe]
  refine ⟨by linear_combination hA + eV, by rw [hbb, ← hκe]; ring, hc4⟩

/-- oblique coordinates of `x5` in the `sdOf` data (A114 (4)) -/
theorem obl5_114e (c : Ctx2b101b x F s t) :
    oblX0 x 5 = 1 - WallEdges.F5 x * (enU x - pp x) ∧
    oblX2 x 5 = WallEdges.F5 x * (enU x + WallEdges.mm x) ∧
    oblX6 x 5 = WallEdges.F5 x * WallEdges.hh x := by
  have W := A54.wd_of A54.psiPos c.N
  have hhp := W.H.hhp
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hf5 : oblX6 x 5 = WallEdges.F5 x * WallEdges.hh x := by
    unfold WallEdges.F5; field_simp
  have hu : WallEdges.F5 x * enU x = 1 - WallEdges.L5 x := by unfold enU; field_simp
  have hd : oblX0 x 5 = WallEdges.L5 x + pp x * WallEdges.F5 x := by
    unfold WallEdges.L5 pp; ring
  have hw : pp x + WallEdges.mm x = omega5 x * WallEdges.hh x := W.H.hwall
  have hf0 : oblX6 x 5 ≠ 0 := by rw [hf5]; exact (mul_pos hF5 hhp).ne'
  have hFw : WallEdges.F5 x * (pp x + WallEdges.mm x) = oblX0 x 5 + oblX2 x 5 - 1 := by
    rw [hw]; unfold WallEdges.F5 omega5; field_simp
  have he5 : oblX2 x 5 = WallEdges.F5 x * (enU x + WallEdges.mm x) := by
    linarith [hFw, hd, hu]
  exact ⟨by linear_combination hd + hu, he5, hf5⟩

/-- `n3` of a vertex of the face `0345`, in oblique coordinates -/
theorem n3_obl_114e (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v = 3 ∨ v = 4 ∨ v = 5) :
    (oblX0 x v - 1) * ⟪F.N 3, x 0 - x 1⟫ + oblX2 x v * ⟪F.N 3, x 2 - x 1⟫ +
      oblX6 x v * Minimality.A101.V3 x F = 0 := by
  have T := Minimality.T24.M4.type24OfFac F
  have h0 : ⟪F.N 3, x v - x 0⟫ = 0 := by
    rw [F.inner_sub 3 v 0, F.zero 3 0 (by decide)]
    rcases hv with rfl | rfl | rfl <;> rw [F.zero 3 _ (by decide)] <;> ring
  have hr := T.rep v
  have e : x v - x 0 = (oblX0 x v - 1) • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
      oblX6 x v • (x 6 - x 1) := by
    have h1 : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; exact hr.trans (by abel)
    rw [show x v - x 0 = (x v - x 1) - (x 0 - x 1) by abel, h1]; module
  rw [e] at h0
  simp only [inner_add_right, real_inner_smul_right] at h0
  unfold Minimality.A101.V3; linarith

theorem bridge_UV_114e (c : W3 x F s t) :
    ∃ U V : ℝ, V = Minimality.A101.V3 x F / ⟪F.N 3, x 0 - x 1⟫ ∧
      (1 - U) * enU x = (1 - V) * (WallEdges.lam x * enU x / (enU x - (1 - WallEdges.lam x))) ∧
      enV4 x - pp x = U * (WallEdges.mm x - enKa x) + V * (WallEdges.hh x + enRR x) := by
  have c2 := ctx2b_of_w3_101b c
  have W := A54.wd_of A54.psiPos c.c.N
  have b := reg2_of_101b c2
  have hα : 0 < ⟪F.N 3, x 0 - x 1⟫ := A80.n3_tiltA F
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  obtain ⟨a4, b4, c4⟩ := obl4_114e c2
  obtain ⟨a5, b5, c5⟩ := obl5_114e c2
  have e3 := n3_obl_114e F 3 (Or.inl rfl)
  have e4 := n3_obl_114e F 4 (Or.inr (Or.inl rfl))
  have e5 := n3_obl_114e F 5 (Or.inr (Or.inr rfl))
  rw [a4, b4, c4] at e4
  rw [a5, b5, c5] at e5
  have o3a : oblX0 x 3 = pp x := rfl
  have o3b : oblX2 x 3 = WallEdges.mm x + (1 - WallEdges.lam x) := by unfold WallEdges.mm; ring
  have o3c : oblX6 x 3 = WallEdges.hh x + WallEdges.lam x := by unfold WallEdges.hh; ring
  rw [o3a, o3b, o3c] at e3
  have hl0 := W.H.lamp
  have hl1 := W.H.lam1
  have hu1 : 1 ≤ enU x := b.hu1
  have huη : 0 < enU x - (1 - WallEdges.lam x) := by linarith
  obtain ⟨U, hU⟩ : ∃ U, ⟪F.N 3, x 2 - x 1⟫ = U * ⟪F.N 3, x 0 - x 1⟫ :=
    ⟨_ / _, (div_mul_cancel₀ _ hα.ne').symm⟩
  obtain ⟨V, hV⟩ : ∃ V, Minimality.A101.V3 x F = V * ⟪F.N 3, x 0 - x 1⟫ :=
    ⟨_ / _, (div_mul_cancel₀ _ hα.ne').symm⟩
  rw [hU, hV] at e3 e4 e5
  have hVd : V = Minimality.A101.V3 x F / ⟪F.N 3, x 0 - x 1⟫ := by rw [hV]; exact (mul_div_cancel_right₀ _ hα.ne').symm
  have E4 : enV4 x - pp x = U * (WallEdges.mm x - enKa x) + V * (WallEdges.hh x + enRR x) := by
    have : WallEdges.F4 x * ⟪F.N 3, x 0 - x 1⟫ * ((enV4 x - pp x) -
        (U * (WallEdges.mm x - enKa x) + V * (WallEdges.hh x + enRR x))) = 0 := by
      linear_combination (-1) * e4
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_pos hF4 hα).ne'
    · linarith
  have E5 : enU x - pp x = U * (enU x + WallEdges.mm x) + V * WallEdges.hh x := by
    have : WallEdges.F5 x * ⟪F.N 3, x 0 - x 1⟫ * ((enU x - pp x) -
        (U * (enU x + WallEdges.mm x) + V * WallEdges.hh x)) = 0 := by
      linear_combination (-1) * e5
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_pos hF5 hα).ne'
    · linarith
  have E3 : 1 - pp x = U * (WallEdges.mm x + (1 - WallEdges.lam x)) +
      V * (WallEdges.hh x + WallEdges.lam x) := by
    have : ⟪F.N 3, x 0 - x 1⟫ * ((1 - pp x) - (U * (WallEdges.mm x + (1 - WallEdges.lam x)) +
        V * (WallEdges.hh x + WallEdges.lam x))) = 0 := by
      linear_combination (-1) * e3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hα.ne'
    · linarith
  refine ⟨U, V, hVd, ?_, E4⟩
  rw [mul_div_assoc', eq_div_iff huη.ne']
  linear_combination (-(enU x)) * (E3 - E5)

set_option maxHeartbeats 1600000 in
/-- `V3 > 0` for `p < η v` (A114 2a), from the pure-real `sc_Vpos` -/
theorem Vpos_114e (c : W3 x F s t) (hp : (sdOf x).p < (1 - (sdOf x).lam) * (sdOf x).v) :
    0 < Minimality.A101.V3 x F := by
  have c2 := ctx2b_of_w3_101b c
  have a := scA_of_2_101b c2
  have b := reg2_of_101b c2
  obtain ⟨q1, q2, k3⟩ := sc8q_2_101b c2
  have k1 := sc10_k1_101b c2
  have k2 := sc10_k2_101k c.c
  have k4 := (sc10_k4k12_101b c2).1
  have c1 := (sc_c13_101b c2).1
  have hα : 0 < ⟪F.N 3, x 0 - x 1⟫ := A80.n3_tiltA F
  obtain ⟨U, V, hVd, hU, hδ⟩ := bridge_UV_114e c
  have := Minimality.A114a.sc_Vpos (U := U) (V := V) (P := (sdOf x).P) (Q := (sdOf x).Q)
    (B0 := (sdOf x).B0) (R0 := (sdOf x).R0) (R := (sdOf x).R) (v0 := (sdOf x).v0)
    a.hp a.hm a.hh a.hκ0 a.hmL a.hθ0 a.hθ1 a.hd0 a.hR0 a.hκm a.hl1 a.hhη b.hu1 b.hv0 b.hv01 b.hv b.hv0v
    b.e1 b.e2 a.eP a.eQ a.eB0 a.eR k1 k2 k3 k4 c1 q1 q2 hp hU hδ
  rw [hVd] at this
  exact (div_pos_iff_of_pos_right hα).1 this

end Minimality.A114e
