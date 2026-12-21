module

public import Minimality.A101
public import Minimality.A114a
public import Minimality.A114g
public import Minimality.A114i
public import Minimality.A114k
public import Minimality.A114e

@[expose] public section

set_option autoImplicit false

namespace Minimality.A114m

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83
open Minimality.A101
open Minimality.A114g Minimality.A114i
open Minimality.A113c

open Minimality.WallEdges (chi dlt F4 F5 L4 L5 K4 mm hh)

section Scalars
variable {p m h κ u v R lam θ d0 Q B0 v0 R0 P D4 D5 L : ℝ}

/-- `R u - η v = u λ + κ` (A114 2c) -/
theorem uR_eta (hu : 0 < u) (hv0 : 0 < v0) (e1 : (1 - lam) / u + lam / v0 = 1)
    (e2 : R = v0 * (1 + κ / u)) (eR : R = v + κ) :
    R * u - (1 - lam) * v = u * lam + κ := by
  have e1' : (1 - lam) * v0 + lam * u = u * v0 := by field_simp at e1; linarith
  have hUR : u * R = v0 * (u + κ) := by rw [e2]; field_simp
  have key : u * ((u - (1 - lam)) * R) = u * (lam * (u + κ)) := by
    linear_combination (u - (1 - lam)) * hUR - (u + κ) * e1'
  have k2 : (u - (1 - lam)) * R = lam * (u + κ) := mul_left_cancel₀ hu.ne' key
  have : v = R - κ := by linarith
  subst this
  linear_combination k2

set_option maxHeartbeats 3200000 in
/-- the three depth gaps at `M` in scalar form for `p < v` (A114 2c; (10) as hypothesis `h10`) -/
theorem gaps_114m (hp : 0 < p) (hm : 0 < m) (hh : 0 < h) (hκ0 : 0 ≤ κ) (hκm : κ < m) (hmL : m ≤ lam)
    (hhη : h ≤ 1 - lam) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hd0 : 0 < d0) (hR0 : 0 ≤ R0)
    (hv : 0 < v) (hpv : p < v) (hu1 : 1 ≤ u) (hl1 : lam < 1)
    (hv0 : 0 < v0) (hv01 : v0 ≤ 1) (hvv0 : v ≤ v0)
    (e1 : (1 - lam) / u + lam / v0 = 1) (e2 : R = v0 * (1 + κ / u))
    (eP : P = R0 + θ * (1 - θ)) (eQ : Q = p * d0 * P) (eR : R = v + κ)
    (eB0 : B0 = v * (1 - θ) + κ) (eL : L = v * R0 - κ * θ)
    (q1 : Q ≤ u * lam * θ) (q2 : Q ≤ (1 - lam) * B0)
    (k1 : R ≤ p + m) (k2 : u ≤ p + h) (k3 : m * u ≤ p * d0 * (R0 + (1 - θ))) (k4 : h * R ≤ p * d0 * (R0 + θ))
    (c2 : θ * d0 ≤ h) (c3 : p * d0 * R0 ≤ m * h)
    (hD5 : 0 < D5) (hD5d : D5 ≤ d0) (hD4 : 0 < D4) (hD4d : D4 ≤ d0)
    (h10 : m ≤ D4 → p * d0 * (1 - θ) - u * (lam - m) ≤ p * D5) :
    0 < Q - D5 * L ∧ (Q - D5 * L) / (u + D5) < B0 ∧
      (Q - D5 * L) / (u + D5) < (Q - D4 * L + R * B0) / (v + D4) := by
  have hl0 : 0 < lam := lt_of_lt_of_le hm hmL
  have hu : 0 < u := by linarith
  have hη : 0 < 1 - lam := by linarith
  have hσ : 0 < 1 - θ := by linarith
  have hPpos : 0 < P := by rw [eP]; exact add_pos_of_nonneg_of_pos hR0 (mul_pos hθ0 hσ)
  have hQpos : 0 < Q := by rw [eQ]; positivity
  obtain ⟨-, hK⟩ := Minimality.A114a.sc_K hp hm hh hκ0 hθ0 hθ1 hd0 hv hpv eR k4 c2
  rw [← eL] at hK
  have hdK0 := Minimality.A114a.sc_dK hp hm hh hκ0 hmL hθ0 hθ1 hd0 hR0 hκm hl1 hhη hu1 hv0 hv01 hv e1 e2
    eP eQ eB0 eR k1 k3 k4 c2 c3 q1 q2 hpv
  have hid : p * (Q - d0 * L) = p * d0 * θ * B0 - (v - p) * Q := by
    rw [eL, eB0, eQ, eP]; ring
  have hdK : d0 * L < Q := by
    have : 0 < p * (Q - d0 * L) := by rw [hid]; linarith
    have := pos_of_mul_pos_right this hp.le
    linarith
  have hB0 : 0 < B0 := by rw [eB0]; exact add_pos_of_pos_of_nonneg (mul_pos hv hσ) hκ0
  have hD5L : D5 * L ≤ d0 * L := mul_le_mul_of_nonneg_right hD5d hK.le
  have g1 : 0 < Q - D5 * L := by linarith
  have hH : u - p ≤ 1 - lam := by linarith
  have hS := Minimality.A114a.sc_gq (D5 := D5) (D4 := D4) hp hm hh hκ0 hmL hθ0 hθ1 hd0 hκm hl1 hhη hu1 hv0 hv01 hv hvv0
    e1 e2 (P := P) eP eQ eB0 eR k1 k2 k4 c2 c3 q2 hpv hQpos (by rw [← eL]; exact hK) (by rw [← eL]; exact hdK)
    hD5 hD4 hD4d h10 hH
  rw [← eL] at hS
  have hE := uR_eta hu hv0 e1 e2 eR
  refine ⟨g1, ?_, ?_⟩
  · rw [div_lt_iff₀ (by linarith)]
    linarith only [q2, mul_le_mul_of_nonneg_right hu1 hB0.le, mul_pos hB0 hD5, mul_nonneg hD5.le hK.le, mul_pos hl0 hB0]
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    have hRp : 0 ≤ R := by rw [eR]; linarith
    have id : (1 - lam) * ((Q - D4 * L + R * B0) * (u + D5) - (Q - D5 * L) * (v + D4)) =
        (Q * (u + κ) - D4 * ((1 - lam) * Q + (1 - lam) * u * L) +
          D5 * (Q * ((1 - lam) + R) + (1 - lam) * v * L)) + R * (u + D5) * ((1 - lam) * B0 - Q) := by
      linear_combination Q * hE
    have : 0 < (1 - lam) * ((Q - D4 * L + R * B0) * (u + D5) - (Q - D5 * L) * (v + D4)) := by
      rw [id]
      exact add_pos_of_pos_of_nonneg hS (mul_nonneg (mul_nonneg hRp (add_pos hu hD5).le) (sub_nonneg.2 q2))
    have := pos_of_mul_pos_right this hη.le
    linarith

/-- (1) `n8 (p A + h C) > 0`, pure real part: `I8, J8` from the incidences of `x3, x4` with facet 346 -/
theorem h8_scalar {F4 I8 J8 : ℝ} (hp : 0 < p) (hm : 0 < m) (hh : 0 < h) (hκ0 : 0 ≤ κ) (hκm : κ < m)
    (hl1 : lam < 1) (hF4 : 0 < F4) (hD4 : m * F4 ≤ 1 - F4 * v)
    (e1 : p * I8 + (m + (1 - lam)) * J8 = 1 - (h + lam))
    (e2 : (1 - F4 * (v - p)) * I8 + F4 * (m - κ) * J8 = 1 - F4 * (h + (v + κ))) :
    0 < p * I8 + h := by
  have hη : 0 < 1 - lam := by linarith
  have key : ((1 - F4 * (v - p)) * (m + (1 - lam)) - p * (F4 * (m - κ))) * (p * I8 + h) =
      (m + (1 - lam)) * (1 - F4 * v) * (p + h) - F4 * m * p * ((1 - lam) + κ) := by
    linear_combination p * (m + (1 - lam)) * e2 - p * (F4 * (m - κ)) * e1
  have hw : F4 * m ≤ 1 - F4 * v := by linarith
  have hFm : 0 < F4 * m := mul_pos hF4 hm
  have hden : 0 < (1 - F4 * (v - p)) * (m + (1 - lam)) - p * (F4 * (m - κ)) := by
    have : (1 - F4 * (v - p)) * (m + (1 - lam)) - p * (F4 * (m - κ)) =
        (m + (1 - lam)) * (1 - F4 * v) + F4 * p * ((1 - lam) + κ) := by ring
    rw [this]; exact add_pos (mul_pos (add_pos hm hη) (hFm.trans_le hw))
      (mul_pos (mul_pos hF4 hp) (add_pos_of_pos_of_nonneg hη hκ0))
  have hnum : 0 < (m + (1 - lam)) * (1 - F4 * v) * (p + h) - F4 * m * p * ((1 - lam) + κ) := by
    have h1 : (m + (1 - lam)) * (F4 * m) * (p + h) ≤ (m + (1 - lam)) * (1 - F4 * v) * (p + h) := by
      linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ (m + (1 - lam)) * (p + h) by positivity)]
    linarith only [h1, mul_pos (mul_pos hFm hp) (sub_pos.2 hκm), mul_pos (mul_pos hFm hh) (add_pos hm hη)]
  rw [← key] at hnum
  exact pos_of_mul_pos_right hnum hden.le

end Scalars

section Geometry
open Minimality.A114e Minimality.A114i Minimality.A114k
variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- the facet-346 incidences of `x3, x4` in oblique coordinates (`κ8 = <N8, C>`) -/
theorem inc8_114m (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v = 3 ∨ v = 4) :
    oblX0 x v * ⟪F.N 8, x 0 - x 1⟫ + oblX2 x v * ⟪F.N 8, x 2 - x 1⟫ +
      oblX6 x v * ⟪F.N 8, x 6 - x 1⟫ = ⟪F.N 8, x 6 - x 1⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have h0 : ⟪F.N 8, x v - x 6⟫ = 0 := by
    rw [F.inner_sub 8 v 6]
    rcases hv with rfl | rfl <;> rw [F.zero 8 _ (by decide), F.zero 8 6 (by decide)] <;> ring
  have hr := T.rep v
  have e : x v - x 6 = (oblX0 x v) • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
      (oblX6 x v - 1) • (x 6 - x 1) := by
    have h1 : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; exact hr.trans (by abel)
    rw [show x v - x 6 = (x v - x 1) - (x 6 - x 1) by abel, h1]; module
  rw [e] at h0
  simp only [inner_add_right, real_inner_smul_right] at h0
  linarith

/-- (step 1) `n8 (T) > 0` for `T = p A + (h + m ξ) C`, given `D4 >= m` -/
theorem h8_114m (c : W3 x F s t) (ξ : ℝ) (hξ0 : 0 ≤ ξ)
    (hD4 : mm x * WallEdges.F4 x ≤ 1 - WallEdges.F4 x * enV4 x) :
    0 < ⟪F.N 8, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (hh x + mm x * ξ) • (x 6 - x 1)⟫ := by
  have c2 := ctx2b_of_w3_101b c
  have a := scA_of_2_101b c2
  have W := A54.wd_of A54.psiPos c.c.N
  have T := Minimality.T24.M4.type24OfFac F
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  obtain ⟨a4, b4, c4⟩ := obl4_114e c2
  have o3b : oblX2 x 3 = WallEdges.mm x + (1 - WallEdges.lam x) := by unfold WallEdges.mm; ring
  have o3c : oblX6 x 3 = WallEdges.hh x + WallEdges.lam x := by unfold WallEdges.hh; ring
  have k8 : 0 < ⟪F.N 8, x 6 - x 1⟫ := by
    rw [F.inner_sub 8 6 1, F.zero 8 6 (by decide)]; linarith [F.neg 8 1 (by decide)]
  set κ8 := ⟪F.N 8, x 6 - x 1⟫ with hκ8
  have i3 := inc8_114m F 3 (Or.inl rfl)
  have i4 := inc8_114m F 4 (Or.inr rfl)
  have o3a : oblX0 x 3 = pp x := rfl
  rw [o3a, o3b, o3c] at i3
  rw [a4, b4, c4] at i4
  have e1 : pp x * (⟪F.N 8, x 0 - x 1⟫ / κ8) + (mm x + (1 - WallEdges.lam x)) * (⟪F.N 8, x 2 - x 1⟫ / κ8) =
      1 - (hh x + WallEdges.lam x) := by
    field_simp; linarith
  have e2 : (1 - WallEdges.F4 x * (enV4 x - pp x)) * (⟪F.N 8, x 0 - x 1⟫ / κ8) +
      WallEdges.F4 x * (mm x - enKa x) * (⟪F.N 8, x 2 - x 1⟫ / κ8) =
      1 - WallEdges.F4 x * (hh x + (enV4 x + enKa x)) := by
    have : enRR x = enV4 x + enKa x := rfl
    rw [this] at i4
    field_simp; linarith
  have hs := h8_scalar (p := pp x) (m := mm x) (h := hh x) (κ := enKa x) (lam := WallEdges.lam x) (v := enV4 x)
    a.hp a.hm a.hh a.hκ0 a.hκm a.hl1 hF4 hD4 e1 e2
  have inT : ⟪F.N 8, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (hh x + mm x * ξ) • (x 6 - x 1)⟫ =
      κ8 * (pp x * (⟪F.N 8, x 0 - x 1⟫ / κ8) + hh x) + mm x * ξ * κ8 := by
    simp only [inner_add_right, real_inner_smul_right]; field_simp; ring
  rw [inT]
  have := mul_pos k8 hs
  have hm0 : 0 < mm x := a.hm
  nlinarith [mul_nonneg (mul_nonneg hm0.le hξ0) k8.le]

end Geometry
end Minimality.A114m
