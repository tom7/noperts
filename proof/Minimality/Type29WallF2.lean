module

public import Minimality.Type29CoreRows
public import Minimality.Type29WallA185

/-!
# Type 29: Farkas certificate wall `F2` on `k < 1` (`HT495a`, `hkfar`)

Weighted sum of six rows (all `≤ 0`):
- `r1`  : `Y.T ≤ 0` (`CoreRowsN` conj. 1)
- `r4b` : `A.X ≤ 0` (`CoreRowsN` conj. 5, using `nu ≤ 0`)
- `r3`  : `-(O - A).P ≤ 0` (`CoreRowsN` conj. 4)
- `r7f` : `(A - X).(A - Z) ≤ 0` (`CoreRowsN` conj. 13, on `k < 1`)
- `ob6` : `U.C ≤ 0` (`OB6` 2nd conjunct)
- `y1`  : `C.P ≤ 0` (`WallGN.CP_nonpos`)

with explicit compact chain-form polynomial multipliers `L1, L2, L3, L7, Lo, Ly`
(`hkfar/chain.cc`). All five Gram columns `(X.X, X.Y, X.Z, Z.Y, Z.Z)` cancel
identically, leaving `Sigma2 * YY ≤ 0`.

Excludes **12,697 / 13,182** `k < 1` lines of `s40.txt` (`hkfar/REPORT.md`).
No `sorry`, no `native_decide`.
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

namespace Minimality.H29.WallF2

def g_of (c k : ℝ) : ℝ := 1 + c - k
def w_of (s t : ℝ) : ℝ := 2 * s * t - s + 1 - t
def Bq_of (a h c e k s t : ℝ) : ℝ :=
  (s - 1) * ((1 - t) * (a - h) * k - e * h * s) + w_of s t * h * (c - k)
def R_of (a h c e k s t : ℝ) : ℝ := s * Bq_of a h c e k s t

def U1_of (b h e k : ℝ) : ℝ := (b + e) * k * (1 - k) - e * (1 - 2 * k) * (k - h)
def U2_of (a h c k : ℝ) : ℝ :=
  (a - c + h - k) * k * (1 - k) + (1 + c - k * (2 * c + 1)) * (k - h)
def U4_of (a h c k : ℝ) : ℝ :=
  -(c * U2_of a h c k) + k * (a - c) * k * (1 - k) - k * c * (c + 1) * (k - h)
def hatA_of (a b h c e k s t : ℝ) : ℝ :=
  -(a * U1_of b h e k * k * s * (s - 1)) +
  e * U2_of a h c k * h * s * (s - 1) +
  ((b + e) * k * (1 - k) + e * (2 * c + 1) * (k - h)) * h * k * s * (s - 1) +
  w_of s t * U4_of a h c k * h
def M2_of (a b h c e k s t : ℝ) : ℝ := -hatA_of a b h c e k s t

def L1_of (a b h c e k s t : ℝ) : ℝ :=
  k * s * (s - 1) * (U1_of b h e k * R_of a h c e k s t - (1 - t) * M2_of a b h c e k s t)
def L2_of (a b h c e k s t : ℝ) : ℝ :=
  g_of c k * h * s * (s - 1) * (s * M2_of a b h c e k s t - U2_of a h c k * R_of a h c e k s t)
def L3_of (a h c e k s t : ℝ) : ℝ :=
  g_of c k * h * k ^ 2 * s * (s - 1) * (1 - k) * R_of a h c e k s t
def L7_of (a h c e k s t : ℝ) : ℝ :=
  g_of c k * h * k * s * (s - 1) * (k - h) * R_of a h c e k s t
def Lo_of (a b h c e k s t : ℝ) : ℝ :=
  g_of c k * h * ((c - k) * s * M2_of a b h c e k s t + U4_of a h c k * R_of a h c e k s t)
def Ly_of (a b h c e k s t : ℝ) : ℝ :=
  g_of c k * h * k * s * (s - 1) * M2_of a b h c e k s t - Lo_of a b h c e k s t

def Sigma2_of (a b h c e k s t : ℝ) : ℝ :=
  -(a - h) * e * L1_of a b h c e k s t + e ^ 2 * L7_of a h c e k s t -
    t * (1 - t) * Lo_of a b h c e k s t

set_option maxHeartbeats 600000 in
/-- **The scalar Farkas certificate (`F2`)**: pure polynomial identity over all 5 Gram entries. -/
theorem f2_scalar {a b h c e k s t i nu j0 v l0 YY : ℝ}
    (hYY : 0 < YY)
    (hL1 : 0 ≤ L1_of a b h c e k s t)
    (hL2 : 0 ≤ L2_of a b h c e k s t)
    (hL3 : 0 ≤ L3_of a h c e k s t)
    (hL7 : 0 ≤ L7_of a h c e k s t)
    (hLo : 0 ≤ Lo_of a b h c e k s t)
    (hLy : 0 ≤ Ly_of a b h c e k s t)
    (hr1 : -a * g_of c k * nu + g_of c k * h * v - (a - h) * e * YY ≤ 0)
    (hr4b : -c * i - e * nu + k * j0 ≤ 0)
    (hr3 : (c - a) * i + (b + e) * nu + (a - c + h - k) * j0 - (b + e) * v + (k - h) * l0 ≤ 0)
    (hr7f : c * (c + 1) * i + e * (2 * c + 1) * nu + (1 + c - k * (2 * c + 1)) * j0 +
        e * (1 - 2 * k) * v + k * (k - 1) * l0 + e ^ 2 * YY ≤ 0)
    (huc : s ^ 2 * i + s * (2 * t - 1) * nu - s * j0 + (1 - t) * v - t * (1 - t) * YY ≤ 0)
    (hy1 : s * i - (1 - t) * nu - s * j0 + (1 - t) * v ≤ 0) :
    Sigma2_of a b h c e k s t ≤ 0 := by
  have hcoef_i :
      L2_of a b h c e k s t * (-c) +
      L3_of a h c e k s t * (c - a) +
      L7_of a h c e k s t * (c * (c + 1)) +
      Lo_of a b h c e k s t * s ^ 2 +
      Ly_of a b h c e k s t * s = 0 := by
    unfold Ly_of L2_of L3_of L7_of Lo_of U4_of U2_of g_of; ring
  have hcoef_j :
      L2_of a b h c e k s t * k +
      L3_of a h c e k s t * (a - c + h - k) +
      L7_of a h c e k s t * (1 + c - k * (2 * c + 1)) +
      Lo_of a b h c e k s t * (-s) +
      Ly_of a b h c e k s t * (-s) = 0 := by
    unfold Ly_of L2_of L3_of L7_of Lo_of U2_of g_of; ring
  have hcoef_v :
      L1_of a b h c e k s t * (g_of c k * h) +
      L3_of a h c e k s t * (-(b + e)) +
      L7_of a h c e k s t * (e * (1 - 2 * k)) +
      Lo_of a b h c e k s t * (1 - t) +
      Ly_of a b h c e k s t * (1 - t) = 0 := by
    unfold Ly_of L1_of L3_of L7_of Lo_of U1_of g_of; ring
  have hcoef_l0 :
      L3_of a h c e k s t * (k - h) +
      L7_of a h c e k s t * (k * (k - 1)) = 0 := by
    unfold L3_of L7_of; ring
  have hcoef_nu :
      L1_of a b h c e k s t * (-a * g_of c k) +
      L2_of a b h c e k s t * (-e) +
      L3_of a h c e k s t * (b + e) +
      L7_of a h c e k s t * (e * (2 * c + 1)) +
      Lo_of a b h c e k s t * (s * (2 * t - 1)) +
      Ly_of a b h c e k s t * (-(1 - t)) = 0 := by
    unfold Ly_of L1_of L2_of L3_of L7_of Lo_of M2_of hatA_of R_of Bq_of w_of g_of
    ring
  have key :
      L1_of a b h c e k s t * (-a * g_of c k * nu + g_of c k * h * v - (a - h) * e * YY) +
      L2_of a b h c e k s t * (-c * i - e * nu + k * j0) +
      L3_of a h c e k s t * ((c - a) * i + (b + e) * nu + (a - c + h - k) * j0 - (b + e) * v + (k - h) * l0) +
      L7_of a h c e k s t * (c * (c + 1) * i + e * (2 * c + 1) * nu + (1 + c - k * (2 * c + 1)) * j0 +
        e * (1 - 2 * k) * v + k * (k - 1) * l0 + e ^ 2 * YY) +
      Lo_of a b h c e k s t * (s ^ 2 * i + s * (2 * t - 1) * nu - s * j0 + (1 - t) * v - t * (1 - t) * YY) +
      Ly_of a b h c e k s t * (s * i - (1 - t) * nu - s * j0 + (1 - t) * v) =
      Sigma2_of a b h c e k s t * YY := by
    unfold Sigma2_of
    linear_combination i * hcoef_i + nu * hcoef_nu + j0 * hcoef_j + v * hcoef_v + l0 * hcoef_l0
  have hsum : Sigma2_of a b h c e k s t * YY ≤ 0 := by
    rw [← key]
    refine add_nonpos (add_nonpos (add_nonpos (add_nonpos (add_nonpos ?_ ?_) ?_) ?_) ?_) ?_
    · exact mul_nonpos_of_nonneg_of_nonpos hL1 hr1
    · exact mul_nonpos_of_nonneg_of_nonpos hL2 hr4b
    · exact mul_nonpos_of_nonneg_of_nonpos hL3 hr3
    · exact mul_nonpos_of_nonneg_of_nonpos hL7 hr7f
    · exact mul_nonpos_of_nonneg_of_nonpos hLo huc
    · exact mul_nonpos_of_nonneg_of_nonpos hLy hy1
  by_contra hc
  push Not at hc
  linarith only [hsum, mul_pos hc hYY]

/-- **The N-level wall `WallF2N`** (`k < 1`, `HT495a`). -/
def WallF2N {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
  N.h2 < 1 →
  N.b0 ≤ -N.a0 * N.t →
  0 ≤ L1_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t →
  0 ≤ L2_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t →
  0 ≤ L3_of (-N.a0) N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t →
  0 ≤ L7_of (-N.a0) N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t →
  0 ≤ Lo_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t →
  0 ≤ Ly_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t →
    Sigma2_of (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t ≤ 0

/-- **`wallF2_of`**: proves `WallF2N` from `CoreRowsN`, `WallGN.CP_nonpos`, and `OB6`. -/
theorem wallF2_of {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCR : CoreRows.CoreRowsN N) :
    WallF2N N := by
  intro hs hq hJ htcse hm1ne hk1 hbt hL1 hL2 hL3 hL7 hLo hLy
  set a := -N.a0; set b := N.b0; set h := N.h0
  set c := -N.a2; set e := -N.b2; set k := N.h2
  set s := N.s; set t := N.t
  have H : Cvx a b h c e k s t := cvx_of N hD.ha2 hD.hb0
  have LtN : Lt N a b h c e k s t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : N.h0 ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := Edge34.hk_of H h1 hq
  have hha : N.h0 < -N.a0 := hA.ha (by linarith) hhk
  have hHM : N.h2 * N.b0 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 := by
    have := hMH hs.le (by linarith) hhk; linarith [mul_comm N.b0 N.h2]
  have hordS : (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) <
      N.s * (N.h2 * N.b0 + N.h0 * -N.b2 - N.h2 + N.h0) := by
    have := hOS hs.le hq hJ; linarith
  have hCP_raw := WallGN.CP_nonpos N hN hD.hOB LtN H hs ht hhk hha hHM hordS
  have hC := hCR hs hq hJ htcse hm1ne
  dsimp only at hC
  obtain ⟨hYT_raw, hUY_raw, -, hOAP_raw, hAXb_raw, -, -, -, -, -, -, hv_raw, hflt_raw, -⟩ := hC
  have hYY : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  set X := x 4 - x 1; set Y := x 5 - x 1; set Z := x 3 - x 1
  set i := ⟪X, X⟫; set nu := ⟪X, Y⟫; set j0 := ⟪X, Z⟫; set v := ⟪Z, Y⟫; set l0 := ⟪Z, Z⟫; set YY := ⟪Y, Y⟫
  have hZX : ⟪Z, X⟫ = j0 := by rw [real_inner_comm]
  have hYX : ⟪Y, X⟫ = nu := by rw [real_inner_comm]
  have hYZ : ⟪Y, Z⟫ = v := by rw [real_inner_comm]
  have eO : x 0 - x 1 = (-a) • X + b • Y + h • Z := by
    dsimp only [X, Y, Z]; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have eA : x 2 - x 1 = (-c) • X + (-e) • Y + k • Z := by
    dsimp only [X, Y, Z]; rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have eC : x 5 - x 6 = (-s) • X + (1 - t) • Y := by
    dsimp only [X, Y]; rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have eU : x 3 - x 6 = Z + (-s) • X + (-t) • Y := by
    dsimp only [Z, X, Y]; rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have eP : x 3 - x 4 = Z - X := by dsimp only [Z, X]; module
  have hr1 : -a * g_of c k * nu + g_of c k * h * v - (a - h) * e * YY ≤ 0 := by
    have hev : ⟪Y, TT x a h c e k⟫ = -a * g_of c k * nu + g_of c k * h * v - (a - h) * e * YY := by
      unfold TT; dsimp only [g_of]
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hYZ, hYX]; ring
    linarith only [hYT_raw, hev]
  have hr3 : (c - a) * i + (b + e) * nu + (a - c + h - k) * j0 - (b + e) * v + (k - h) * l0 ≤ 0 := by
    have eOA : x 0 - x 2 = (c - a) • X + (b + e) • Y + (h - k) • Z := by
      rw [show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by module, eO, eA]; module
    have hev : -⟪x 0 - x 2, x 3 - x 4⟫ =
        (c - a) * i + (b + e) * nu + (a - c + h - k) * j0 - (b + e) * v + (k - h) * l0 := by
      rw [eOA, eP]
      simp only [inner_add_left, inner_sub_right, real_inner_smul_left, hZX, hYX, hYZ]; ring
    linarith only [hOAP_raw, hev]
  have hr7f : c * (c + 1) * i + e * (2 * c + 1) * nu + (1 + c - k * (2 * c + 1)) * j0 +
      e * (1 - 2 * k) * v + k * (k - 1) * l0 + e ^ 2 * YY ≤ 0 := by
    have hraw := hflt_raw hk1
    have eAX : x 2 - x 4 = (-(c + 1)) • X + (-e) • Y + k • Z := by
      rw [show x 2 - x 4 = (x 2 - x 1) - X by dsimp only [X]; module, eA]; module
    have eAZ : x 2 - x 3 = (-c) • X + (-e) • Y + (k - 1) • Z := by
      rw [show x 2 - x 3 = (x 2 - x 1) - Z by dsimp only [Z]; module, eA]; module
    have hev : ⟪x 2 - x 4, x 2 - x 3⟫ =
        c * (c + 1) * i + e * (2 * c + 1) * nu + (1 + c - k * (2 * c + 1)) * j0 +
          e * (1 - 2 * k) * v + k * (k - 1) * l0 + e ^ 2 * YY := by
      rw [eAX, eAZ]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hZX, hYX, hYZ]; ring
    linarith only [hraw, hev]
  have hUC_raw : ⟪x 3 - x 6, x 5 - x 6⟫ ≤ 0 := hD.hOB.2.1
  have huc : s ^ 2 * i + s * (2 * t - 1) * nu - s * j0 + (1 - t) * v - t * (1 - t) * YY ≤ 0 := by
    have hev : ⟪x 3 - x 6, x 5 - x 6⟫ =
        s ^ 2 * i + s * (2 * t - 1) * nu - s * j0 + (1 - t) * v - t * (1 - t) * YY := by
      rw [eU, eC]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hZX, hYX, hYZ]; ring
    linarith only [hUC_raw, hev]
  have hy1 : s * i - (1 - t) * nu - s * j0 + (1 - t) * v ≤ 0 := by
    have hev : ⟪x 5 - x 6, x 3 - x 4⟫ = s * i - (1 - t) * nu - s * j0 + (1 - t) * v := by
      rw [eC, eP]
      simp only [inner_add_left, inner_sub_right, real_inner_smul_left, hYZ, hYX]; ring
    linarith only [hCP_raw, hev]
  have hnu : nu ≤ 0 := by
    have hUY : 0 ≤ v - s * nu - t * YY := by
      have hev : ⟪x 3 - x 6, Y⟫ = v - s * nu - t * YY := by
        rw [eU]; simp only [inner_add_left, real_inner_smul_left]; ring
      linarith only [hUY_raw, hev]
    have ha0 : 0 < a := H.ha
    have q1 := mul_nonneg ha0.le hUY
    have q2 : (b - a * t) * YY ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hYY.le
    have q3 : a * s * nu ≤ 0 := by linarith only [q1, q2, hv_raw]
    by_contra hc; push Not at hc
    linarith only [q3, mul_pos (mul_pos ha0 H.hs) hc]
  have hr4b : -c * i - e * nu + k * j0 ≤ 0 := by
    have hraw := hAXb_raw hnu
    have hev : ⟪x 2 - x 1, X⟫ = -c * i - e * nu + k * j0 := by
      rw [eA]; simp only [inner_add_left, real_inner_smul_left, hYX, hZX]; ring
    linarith only [hraw, hev]
  exact f2_scalar hYY hL1 hL2 hL3 hL7 hLo hLy hr1 hr4b hr3 hr7f huc hy1

/-! ## `HT497a`: `Bq > 0` (`A196` §1d `(9)`), `L3 > 0`, and `L7 > 0` -/

/-- Exact identity `(9)` of `A196` §1d. -/
theorem Bq_eq (a h c e k s t : ℝ) :
    Bq_of a h c e k s t =
      (s - 1) * (1 - t) * (a * k - h * c) + s * h * (t * (c - k) - (s - 1) * e) := by
  unfold Bq_of w_of; ring

/-- `Bq_of > 0` from `s > 1`, `t < 1`, `h > 0`, `h * c < a * k`, and `0 < t * (c - k) - (s - 1) * e`. -/
theorem Bq_pos_of {a h c e k s t : ℝ}
    (hs : 1 < s) (ht : t < 1) (hh : 0 < h)
    (hak : h * c < a * k) (hgn : 0 < t * (c - k) - (s - 1) * e) :
    0 < Bq_of a h c e k s t := by
  rw [Bq_eq]
  have h1 : 0 < (s - 1) * (1 - t) * (a * k - h * c) :=
    mul_pos (mul_pos (by linarith only [hs]) (by linarith only [ht])) (by linarith only [hak])
  have h2 : 0 < s * h * (t * (c - k) - (s - 1) * e) :=
    mul_pos (mul_pos (by linarith only [hs]) hh) hgn
  linarith only [h1, h2]

/-- `R_of > 0` under the same conditions. -/
theorem R_pos_of {a h c e k s t : ℝ}
    (hs : 1 < s) (ht : t < 1) (hh : 0 < h)
    (hak : h * c < a * k) (hgn : 0 < t * (c - k) - (s - 1) * e) :
    0 < R_of a h c e k s t :=
  mul_pos (by linarith only [hs]) (Bq_pos_of hs ht hh hak hgn)

/-- `L3_of > 0` on `F2` unconditionally from `g > 0`, `h > 0`, `0 < k < 1`, `s > 1`, `t < 1`,
`h * c < a * k`, and `WallGNN`'s first conjunct `0 < t * (c - k) - (s - 1) * e`. -/
theorem L3_pos_of {a h c e k s t : ℝ}
    (hs : 1 < s) (ht : t < 1) (hh : 0 < h) (hk : 0 < k) (hk1 : k < 1) (hg : 0 < g_of c k)
    (hak : h * c < a * k) (hgn : 0 < t * (c - k) - (s - 1) * e) :
    0 < L3_of a h c e k s t := by
  unfold L3_of
  have hR : 0 < R_of a h c e k s t := R_pos_of hs ht hh hak hgn
  have hs1 : 0 < s - 1 := by linarith only [hs]
  have hs0 : 0 < s := by linarith only [hs]
  have h1k : 0 < 1 - k := by linarith only [hk1]
  positivity

/-- `L7_of > 0` on `F2` unconditionally from `g > 0`, `0 < h < k`, `s > 1`, `t < 1`,
`h * c < a * k`, and `WallGNN`'s first conjunct `0 < t * (c - k) - (s - 1) * e`. -/
theorem L7_pos_of {a h c e k s t : ℝ}
    (hs : 1 < s) (ht : t < 1) (hh : 0 < h) (hhk : h < k) (hg : 0 < g_of c k)
    (hak : h * c < a * k) (hgn : 0 < t * (c - k) - (s - 1) * e) :
    0 < L7_of a h c e k s t := by
  unfold L7_of
  have hR : 0 < R_of a h c e k s t := R_pos_of hs ht hh hak hgn
  have hk : 0 < k := by linarith only [hh, hhk]
  have hkh : 0 < k - h := by linarith only [hhk]
  have hs1 : 0 < s - 1 := by linarith only [hs]
  have hs0 : 0 < s := by linarith only [hs]
  positivity

end Minimality.H29.WallF2
