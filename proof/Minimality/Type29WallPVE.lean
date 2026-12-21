module

public import Minimality.Type29CoreRows
public import Minimality.Type29PerpV
public import Minimality.Type29WallA185

/-!
# Type 29: the perpendicular-exchange wall (Astra A189 §1)

Five core rows `Y.T ≤ 0`, `U.Y ≥ 0`, `A.X ≤ 0` (the moving row; `ν ≤ 0` follows from
`U.Y ≥ 0`, `v ≤ b/a` and `b ≤ a t`), `C.P ≤ 0` (`WallGN.CP_nonpos`) and
`(aX - bY).E ≥ 0` (the second conjunct of `WallPerpVN`, multiplied by `YY`) combine,
with weights `a s l`, `a K` and `s r` on the last three (they cancel `X.X`, `X.Z`),
then `Λ` and `g (c₂ D + h Λ)` on the slacks of `Y.T`, `U.Y` (they cancel `ν`, `v`), into
`g D · (...) - Λ (-Y.T) - M₂ (U.Y) = G₄ · YY`.  Hence `Λ ≥ 0 → G₄ ≤ 0`, letters only.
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

namespace Minimality.H29.WallPVE

variable {x : Fin 7 → ℝ³}

/-- Astra's `Λ` (A189 (3)), times `a s`. -/
def lam (a b h c e k s t : ℝ) : ℝ :=
  a * (k * a - h * c) * (1 - t) * (s - 1) - a * s * ((a - h) * e - (c - k) * (1 - b))
    - s * (c - k) * b * (a - h * s)

/-- Astra's `G₀` (A189 (4)), times `a s g D`. -/
def gee (a b h c e k s t : ℝ) : ℝ :=
  a * (k * a - h * c) * (1 - t) * (a - h) * (t * (1 + c - k) - (s - 1) * e)
    + a * s * ((a - h) * e - (c - k) * (1 - b)) * ((a - h) * e - h * t * (1 + c - k))
    - s * (c - k) * b * (a - h * s) * ((1 + c - k) * (1 - b) - (a - h) * e)

/-- The wall: on the main side, off the ties, `b ≤ a t` and `Λ ≥ 0` force `G₀ ≤ 0`. -/
def WallPVEN (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
  N.b0 ≤ -N.a0 * N.t →
  0 ≤ lam (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t →
    gee (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t ≤ 0

/-- The scalar certificate (Gram entries `i = X.X`, `j = X.Z`, `ν = X.Y`, `v = Z.Y`, `YY`). -/
theorem pve_scalar {a b h c e k s t i j nu v YY : ℝ}
    (ha : 0 < a) (hs : 1 < s) (ht : t < 1) (hb : 0 < b) (hha : h < a) (hck : k ≤ c)
    (hK : 0 ≤ k * a - h * c) (hD : h * s < a) (hYY : 0 < YY) (hh : 0 ≤ h)
    (hAX : -c * i - e * nu + k * j ≤ 0)
    (hE : a ^ 2 * i - a * h * j - a * (2 * b - 1) * nu + b * (b - 1) * YY + b * h * v ≤ 0)
    (hCP : (1 - t) * (v - nu) - s * (j - i) ≤ 0)
    (hYT : 0 ≤ a * (1 + c - k) * nu - h * (1 + c - k) * v + (a - h) * e * YY)
    (hUY : 0 ≤ v - s * nu - t * YY)
    (hL : 0 ≤ lam a b h c e k s t) :
    gee a b h c e k s t ≤ 0 := by
  have hl : 0 ≤ a - h := by linarith
  have hr : 0 ≤ c - k := by linarith
  have hg : 0 < 1 + c - k := by linarith
  have hDp : 0 < a - h * s := by linarith
  have hc2 : 0 ≤ s * (c - k) * b * h + a * (k * a - h * c) * (1 - t) := by
    have h1 : 0 ≤ s * (c - k) * b * h := by positivity
    have h2 : 0 ≤ a * (k * a - h * c) * (1 - t) := mul_nonneg (mul_nonneg ha.le hK) (by linarith)
    linarith
  have hM2 : 0 ≤ (1 + c - k) * ((s * (c - k) * b * h + a * (k * a - h * c) * (1 - t)) * (a - h * s)
      + h * lam a b h c e k s t) := by positivity
  have h1 : 0 ≤ a * s * (a - h) := by positivity
  have h2 : 0 ≤ s * (c - k) := by positivity
  have h3 : 0 ≤ a * (k * a - h * c) := mul_nonneg ha.le hK
  have hcomb : a * s * (a - h) * (-c * i - e * nu + k * j)
      + s * (c - k) * (a ^ 2 * i - a * h * j - a * (2 * b - 1) * nu + b * (b - 1) * YY + b * h * v)
      + a * (k * a - h * c) * ((1 - t) * (v - nu) - s * (j - i)) ≤ 0 := by
    have q1 := mul_nonpos_of_nonneg_of_nonpos h1 hAX
    have q2 := mul_nonpos_of_nonneg_of_nonpos h2 hE
    have q3 := mul_nonpos_of_nonneg_of_nonpos h3 hCP
    linarith
  have key : gee a b h c e k s t * YY =
      (1 + c - k) * (a - h * s) * (a * s * (a - h) * (-c * i - e * nu + k * j)
        + s * (c - k) * (a ^ 2 * i - a * h * j - a * (2 * b - 1) * nu + b * (b - 1) * YY + b * h * v)
        + a * (k * a - h * c) * ((1 - t) * (v - nu) - s * (j - i)))
      - lam a b h c e k s t * (a * (1 + c - k) * nu - h * (1 + c - k) * v + (a - h) * e * YY)
      - (1 + c - k) * ((s * (c - k) * b * h + a * (k * a - h * c) * (1 - t)) * (a - h * s)
          + h * lam a b h c e k s t) * (v - s * nu - t * YY) := by
    unfold lam gee; ring
  have hgD : 0 ≤ (1 + c - k) * (a - h * s) := by positivity
  have q4 := mul_nonpos_of_nonneg_of_nonpos hgD hcomb
  have q5 := mul_nonneg hL hYT
  have q6 := mul_nonneg hM2 hUY
  have hneg : gee a b h c e k s t * YY ≤ 0 := by rw [key]; linarith
  by_contra hc
  push Not at hc
  linarith [mul_pos hc hYY]

/-- The E row: `WallPerpVN`'s second conjunct, times `YY`, is `(aX - bY).E ≥ 0`. -/
theorem e_row {a b h nu YY XO OY i j v : ℝ} (hh : 0 < h) (hYY : 0 < YY)
    (hXO : XO = -a * i + b * nu + h * j) (hOY : OY = -a * nu + b * YY + h * v)
    (H : a * h * -(1 / h * (XO - OY / YY * nu)) ≤ (1 - OY / YY) * (b * YY - a * nu)) :
    a ^ 2 * i - a * h * j - a * (2 * b - 1) * nu + b * (b - 1) * YY + b * h * v ≤ 0 := by
  have h1 : a * h * -(1 / h * (XO - OY / YY * nu)) = -a * (XO - OY / YY * nu) := by
    field_simp
  rw [h1] at H
  have hz : OY / YY * YY = OY := by field_simp
  have H2 : YY * (-a * (XO - OY / YY * nu) - (1 - OY / YY) * (b * YY - a * nu)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hYY.le (by linarith)
  have hid : YY * (-a * (XO - OY / YY * nu) - (1 - OY / YY) * (b * YY - a * nu)) =
      YY * (a ^ 2 * i - a * h * j - a * (2 * b - 1) * nu + b * (b - 1) * YY + b * h * v) := by
    rw [hXO]
    linear_combination (b * YY) * hz + (b * YY) * hOY
  rw [hid] at H2
  by_contra hc
  push Not at hc
  linarith [mul_pos hYY hc]

/-- **`wallPVE_of`**: the wall from the core rows, `WallPerpVN` and `C.P ≤ 0`. -/
theorem wallPVE_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCK : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → N.h2 ≤ -N.a2)
    (hH4 : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0)
    (hGN : WallA185.WallGNN N) (hCR : CoreRows.CoreRowsN N) (hPV : PerpV.WallPerpVN N) :
    WallPVEN N := by
  intro hs hq hJ htcse hm1ne hbt hL
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have LtN : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : N.h0 ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := Edge34.hk_of H h1 hq
  have hha : N.h0 < -N.a0 := hA.ha (by linarith) hhk
  have hHM : N.h2 * N.b0 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 := by
    have := hMH hs.le (by linarith) hhk; linarith [mul_comm N.b0 N.h2]
  have hordS : (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) <
      N.s * (N.h2 * N.b0 + N.h0 * -N.b2 - N.h2 + N.h0) := by
    have := hOS hs.le hq hJ; linarith
  have hCP := WallGN.CP_nonpos N hN hD.hOB LtN H hs ht hhk hha hHM hordS
  have hck : N.h2 ≤ -N.a2 := hCK hs hq
  have h4 : N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0 := hH4 hs hq hJ
  have hsa : N.h0 * N.s < -N.a0 := (hGN hs hq hJ).2
  have hh0 : 0 < N.h0 := H.hh
  have hb0 : 0 < N.b0 := H.hb
  have hYY : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hC := hCR hs hq hJ htcse hm1ne
  dsimp only at hC
  obtain ⟨hYT, hUY, -, -, hAXb, -, -, -, -, -, -, hv, -, -⟩ := hC
  have hP := hPV hs hq hJ htcse hm1ne
  dsimp only at hP
  obtain ⟨-, hE2, -, -⟩ := hP
  -- vector identities
  have eO : x 0 - x 1 = N.a0 • (x 4 - x 1) + N.b0 • (x 5 - x 1) + N.h0 • (x 3 - x 1) := by
    rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have eA : x 2 - x 1 = N.a2 • (x 4 - x 1) + N.b2 • (x 5 - x 1) + N.h2 • (x 3 - x 1) := by
    rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have eC : x 5 - x 6 = (-N.s) • (x 4 - x 1) + (1 - N.t) • (x 5 - x 1) := by
    rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have eP : x 3 - x 4 = (x 3 - x 1) + (-1 : ℝ) • (x 4 - x 1) := by module
  have eU : x 3 - x 6 = (x 3 - x 1) + (-N.s) • (x 4 - x 1) + (-N.t) • (x 5 - x 1) := by
    rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
  set X := x 4 - x 1 with hX
  set Y := x 5 - x 1 with hY
  set Z := x 3 - x 1 with hZ
  have hXO : ⟪X, x 0 - x 1⟫ = -(-N.a0) * ⟪X, X⟫ + N.b0 * ⟪X, Y⟫ + N.h0 * ⟪X, Z⟫ := by
    rw [eO]; simp only [inner_add_right, real_inner_smul_right]; ring
  have hOY : ⟪x 0 - x 1, Y⟫ = -(-N.a0) * ⟪X, Y⟫ + N.b0 * ⟪Y, Y⟫ + N.h0 * ⟪Z, Y⟫ := by
    rw [eO]; simp only [inner_add_left, real_inner_smul_left]; ring
  have hE := e_row (a := -N.a0) (b := N.b0) (h := N.h0) (nu := ⟪X, Y⟫) (YY := ⟪Y, Y⟫)
    (i := ⟪X, X⟫) (j := ⟪X, Z⟫) (v := ⟪Z, Y⟫) (XO := ⟪X, x 0 - x 1⟫) (OY := ⟪x 0 - x 1, Y⟫) hh0 hYY (by rw [hXO]) (by rw [hOY])
    (by simpa only [inner_smul_right, inner_sub_right, real_inner_smul_right] using hE2)
  have hAX : ⟪x 2 - x 1, X⟫ = N.a2 * ⟪X, X⟫ + N.b2 * ⟪X, Y⟫ + N.h2 * ⟪X, Z⟫ := by
    rw [eA]; simp only [inner_add_left, real_inner_smul_left, real_inner_comm X Y]
    rw [real_inner_comm X Z]
  have hCPe : ⟪x 5 - x 6, x 3 - x 4⟫ = (1 - N.t) * (⟪Z, Y⟫ - ⟪X, Y⟫) - N.s * (⟪X, Z⟫ - ⟪X, X⟫) := by
    rw [eC, eP]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm X Y, real_inner_comm X Z, real_inner_comm Z Y]
    ring
  have hUYe : ⟪x 3 - x 6, Y⟫ = ⟪Z, Y⟫ - N.s * ⟪X, Y⟫ - N.t * ⟪Y, Y⟫ := by
    rw [eU]; simp only [inner_add_left, real_inner_smul_left]; ring
  have hYTe : ⟪Y, TT x (-N.a0) N.h0 (-N.a2) (-N.b2) N.h2⟫ =
      N.h0 * (1 + -N.a2 - N.h2) * ⟪Z, Y⟫ - -N.a0 * (1 + -N.a2 - N.h2) * ⟪X, Y⟫
        - -N.b2 * (-N.a0 - N.h0) * ⟪Y, Y⟫ := by
    unfold TT
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm Z Y, real_inner_comm X Y]
  rw [hUYe] at hUY
  rw [hYTe] at hYT
  rw [hCPe] at hCP
  -- nu <= 0 from U.Y >= 0, v <= b/a, b <= a t
  have hnu : ⟪X, Y⟫ ≤ 0 := by
    have hvZ : -N.a0 * ⟪Z, Y⟫ ≤ N.b0 * ⟪Y, Y⟫ := hv
    have ha0 : (0:ℝ) < -N.a0 := by linarith
    have q := mul_nonneg ha0.le hUY
    have h2 : (N.b0 - -N.a0 * N.t) * ⟪Y, Y⟫ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hYY.le
    have h3 : -N.a0 * N.s * ⟪X, Y⟫ ≤ 0 := by linarith
    by_contra hc
    push Not at hc
    have := mul_pos (mul_pos ha0 (by linarith : (0:ℝ) < N.s)) hc
    linarith
  have hAX0 := hAXb hnu
  rw [hAX] at hAX0
  exact pve_scalar (i := ⟪X, X⟫) (j := ⟪X, Z⟫) (nu := ⟪X, Y⟫) (v := ⟪Z, Y⟫) (YY := ⟪Y, Y⟫)
    (by linarith) hs ht hb0 hha hck (by nlinarith) hsa hYY hh0.le
    (by linarith) hE hCP (by linarith) (by linarith) hL

end Minimality.H29.WallPVE
