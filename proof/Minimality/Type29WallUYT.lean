module

public import Minimality.Type29CoreRows
public import Minimality.Type29WallA185

/-!
# Type 29: the scalar wall from `Y.T ≤ 0`, `U.Y ≥ 0` and `v ≤ b/a`

Eliminating `ν = X.Y` between the core rows `Y.T ≤ 0` and `U.Y ≥ 0` (weights `s` and `a g`)
gives `(s h - a) g v + (a g t - s e (a - h)) YY ≤ 0`; since `a > h s` and `g > 0` the
coefficient of `v = Z.Y` is negative, so `v ≤ (b/a) YY` turns this into a condition on the
letters alone:  `g (s h - a) b + a² g t ≤ s a (a - h) e`.
(Found as the dominant pair certificate of the exact A187 elimination: it closes 184 of
200 residue shapes, EXACT.)
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallUYT

variable {x : Fin 7 → ℝ³}

/-- The letter inequality forced by `Y.T ≤ 0`, `U.Y ≥ 0` and `v ≤ b/a` (main side, off the ties). -/
def WallUYTN (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
    (1 + -N.a2 - N.h2) * (N.s * N.h0 - -N.a0) * N.b0 + (-N.a0) ^ 2 * (1 + -N.a2 - N.h2) * N.t
      ≤ N.s * -N.a0 * (-N.a0 - N.h0) * -N.b2

/-- The scalar core: `Y.T ≤ 0`, `U.Y ≥ 0`, `a v ≤ b YY` with `a > h s`, `g > 0`, `YY > 0`. -/
theorem uyt_scalar {a b h e g s t YY nu v : ℝ} (ha : 0 < a) (hg : 0 < g) (hs : 0 < s)
    (hsa : h * s < a) (hYY : 0 < YY)
    (hYT : h * g * v - a * g * nu - e * (a - h) * YY ≤ 0)
    (hUY : 0 ≤ v - s * nu - t * YY) (hv : a * v ≤ b * YY) :
    g * (s * h - a) * b + a ^ 2 * g * t ≤ s * a * (a - h) * e := by
  -- s * hYT + a g * hUY : (s h - a) g v + (a g t - s e (a-h)) YY ≤ 0
  have h1 : (s * h - a) * g * v + (a * g * t - s * e * (a - h)) * YY ≤ 0 := by
    nlinarith [mul_nonneg hs.le (neg_nonneg.2 hYT), mul_nonneg (mul_pos ha hg).le hUY]
  -- multiply by a and use a v ≤ b YY with the negative coefficient (s h - a) g
  have hc : 0 ≤ (a - s * h) * g := mul_nonneg (by linarith) hg.le
  have h2 : ((s * h - a) * g * b + a * (a * g * t - s * e * (a - h))) * YY ≤ 0 := by
    linear_combination a * h1 + mul_le_mul_of_nonneg_left hv hc
  have h3 : (s * h - a) * g * b + a * (a * g * t - s * e * (a - h)) ≤ 0 := by
    by_contra hc'
    push Not at hc'
    nlinarith [mul_pos hc' hYY]
  linarith [h3]

theorem wallUYT_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hGA : ChamberGA.WallGAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCK : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → N.h2 ≤ -N.a2)
    (hH4 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0)
    (hU : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)))
    (hM : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 →
      (-N.a0 - N.h0) * -N.b2 ≤ (1 - N.b0) * (1 + -N.a2 - N.h2))
    (hK2S : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.t * -N.a2 ≠ N.s * -N.b2 → (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
      N.h0 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧
        (N.h2 < 1 → N.h2 * N.b0 + N.h0 * -N.b2 < N.h2 * -N.a0 - N.h0 * -N.a2 ∧ -N.a2 < -N.a0 ∧
          N.h0 * (N.h0 * -N.a2 + -N.a0 * (1 - N.h2)) < N.h2 * (-N.a0 - N.h0) * (N.h2 * -N.a0 - N.h0 * -N.a2)))
    (hGN : WallA185.WallGNN N) : WallUYTN N := by
  intro hs hq hJ htcse hm1ne
  have hC := CoreRows.coreRows_of N hN hD ht hMH hA hGA hOS hCK hH4 hU hM hK2S hs hq hJ htcse hm1ne
  dsimp only at hC
  obtain ⟨hYT, hUY, -, -, -, -, -, -, -, -, -, hv, -, -⟩ := hC
  have hsa : N.h0 * N.s < -N.a0 := (hGN hs hq hJ).2
  have hck : N.h2 ≤ -N.a2 := hCK hs hq
  have hh0 : 0 < N.h0 := (cvx_of N hD.ha2 hD.hb0).hh
  have hYY : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hR : x 3 - x 6 = (x 3 - x 1) - N.s • (x 4 - x 1) - N.t • (x 5 - x 1) := by
    have : x 6 - x 1 = N.s • (x 4 - x 1) + N.t • (x 5 - x 1) := by
      rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
    rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, this]; abel
  rw [hR, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at hUY
  unfold TT at hYT
  rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm (x 3 - x 1) (x 5 - x 1),
    real_inner_comm (x 4 - x 1) (x 5 - x 1)] at hYT
  have := uyt_scalar (a := -N.a0) (b := N.b0) (h := N.h0) (e := -N.b2) (g := 1 + -N.a2 - N.h2)
    (s := N.s) (t := N.t) (nu := ⟪x 4 - x 1, x 5 - x 1⟫) (v := ⟪x 3 - x 1, x 5 - x 1⟫)
    (by nlinarith) (by linarith) (by linarith) hsa hYY (by linarith) (by linarith) hv
  linarith

end Minimality.H29.WallUYT
