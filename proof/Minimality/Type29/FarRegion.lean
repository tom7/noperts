module

public import Minimality.Type29.TieS1b
public import Minimality.Type29.Far
public import Minimality.Type29.TieM1Wire

/-!
# Type 29: the region of the far pentagon (`m < 1`)

Letters as in `Type29.Transport`; `P = x3 - x4`, `D = x2 - x3`, `X = x4 - x1`, `Y = x5 - x1`, `T` the line of the facets 015 and 234 (`TT`), `Q` the line of 012 and 1456 (`QQ`),
`K = k a - h c`, `H = k b + h e`, `g = 1 + c - k`, `α = h c + a (1 - k)`, `m₁ = g (1 - b) - e (a - h) > 0` (that is `m < 1`), `κ = h (1 + e) - k (1 - b)` (`κ < K` is the class inequality).
Suppose `0 ≤ ⟪D, Q⟫` (otherwise `Transport.endgame` closes the shape).  In units of `⟪Y, P⟫ > 0`:
* `⟪Y, T⟫ ≤ 0` bounds `-⟪Y, D⟫` from below, and `0 ≤ ⟪D, Q⟫` bounds `-⟪X, D⟫` from below.
* The exchange at `P` (`PRows.exchange2`) has two cases.  Either `κ/K ≤ ⟪X, P⟫ ≤ (1 - t)/s` and `⟪P, T⟫` is small, or `(1 - t)/s ≤ ⟪X, P⟫ ≤ κ/K` and it is large; so the shape decides the case.
* So one inequality in the shape gives `0 < ⟪x2 - x4, D⟫` (`k < 1`) or `0 < ⟪x2 - x4, R⟫` (`1 ≤ k`), and the side conditions of the pentagon 20564 at the far end of the plane of 234 (`Far.row_D`, `Far.row_R`) follow.
The proof is Astra's (A176, section 1), simplified with the third row of `exchange2`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView

namespace Minimality.H29.FarRegion
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

open Minimality.H29.ChamberJ

section scalar
variable {a b h c e k s t : ℝ}

/-- The shape condition: `E_x` if `(1 - t)/s ≤ κ/K`, `E_μ` if `κ/K ≤ (1 - t)/s`; for `k < 1` and for `1 ≤ k`. -/
structure RegionFar (a b h c e k s t : ℝ) : Prop extends GuardT a b h c e k s t where
  hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hm : 0 < (1 + c - k) * (1 - b) - e * (a - h)
  hq : a * (1 - k) - c * (1 - h) ≤ 0
  h1 : h ≤ 1
  hne : t * c ≠ s * e
  hx : (1 - t) * (k * a - h * c) ≤ s * (h * (1 + e) - k * (1 - b)) →
    (k < 1 ∧ k * (a - h) * ((h * c + a * (1 - k)) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) +
        (1 - k) * (k * a - h * c) * ((1 + c - k) * (1 - b) - e * (a - h))) <
      h * (1 + c - k) * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)))) ∨
    (1 ≤ k ∧ (a - h) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) <
      ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)))
  hμ : s * (h * (1 + e) - k * (1 - b)) ≤ (1 - t) * (k * a - h * c) →
    (k < 1 ∧ k * (a - h) * ((k * a - h * c) * (s * (1 - k) * ((1 + c - k) * (1 - b) - e * (a - h)) + (h * c + a * (1 - k)) * ((1 + c - k) * (1 - t) + s * e))) <
      s * (h * (1 + c - k) * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k))))) ∨
    (1 ≤ k ∧ (a - h) * ((k * a - h * c) * ((1 + c - k) * (1 - t) + s * e)) <
        s * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k))) ∧
      (k - 1) * (a - h) * ((1 - t) * (k * a - h * c) - s * (h * (1 + e) - k * (1 - b))) <
        (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) * (h * c + a * (1 - k)))

/-- `RegionFar` with `m1 ≥ 0` (at `m1 = 0` the rows of `TieM1Wire`, Hydrogen HT480d/f). -/
structure RegionFar0 (a b h c e k s t : ℝ) : Prop extends GuardT a b h c e k s t where
  hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hm : 0 ≤ (1 + c - k) * (1 - b) - e * (a - h)
  hq : a * (1 - k) - c * (1 - h) ≤ 0
  h1 : h ≤ 1
  hne : t * c ≠ s * e
  hx : (1 - t) * (k * a - h * c) ≤ s * (h * (1 + e) - k * (1 - b)) →
    (k < 1 ∧ k * (a - h) * ((h * c + a * (1 - k)) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) +
        (1 - k) * (k * a - h * c) * ((1 + c - k) * (1 - b) - e * (a - h))) <
      h * (1 + c - k) * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)))) ∨
    (1 ≤ k ∧ (a - h) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) <
      ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)))
  hμ : s * (h * (1 + e) - k * (1 - b)) ≤ (1 - t) * (k * a - h * c) →
    (k < 1 ∧ k * (a - h) * ((k * a - h * c) * (s * (1 - k) * ((1 + c - k) * (1 - b) - e * (a - h)) + (h * c + a * (1 - k)) * ((1 + c - k) * (1 - t) + s * e))) <
      s * (h * (1 + c - k) * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k))))) ∨
    (1 ≤ k ∧ (a - h) * ((k * a - h * c) * ((1 + c - k) * (1 - t) + s * e)) <
        s * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k))) ∧
      (k - 1) * (a - h) * ((1 - t) * (k * a - h * c) - s * (h * (1 + e) - k * (1 - b))) <
        (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) * (h * c + a * (1 - k)))

/-- `RegionFarT` with `m1 ≥ 0` (at `m1 = 0` the rows of `TieM1Wire`, Hydrogen HT480d/f). -/
structure RegionFar0T (a b h c e k s t : ℝ) : Prop extends GuardT a b h c e k s t where
  hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hm : 0 ≤ (1 + c - k) * (1 - b) - e * (a - h)
  hq : a * (1 - k) - c * (1 - h) ≤ 0
  h1 : h ≤ 1
  hx : (1 - t) * (k * a - h * c) ≤ s * (h * (1 + e) - k * (1 - b)) →
    (k < 1 ∧ k * (a - h) * ((h * c + a * (1 - k)) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) +
        (1 - k) * (k * a - h * c) * ((1 + c - k) * (1 - b) - e * (a - h))) <
      h * (1 + c - k) * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)))) ∨
    (1 ≤ k ∧ (a - h) * ((1 + c - k) * (h * (1 + e) - k * (1 - b)) + e * (k * a - h * c)) <
      ((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k)))
  hμ : s * (h * (1 + e) - k * (1 - b)) ≤ (1 - t) * (k * a - h * c) →
    (k < 1 ∧ k * (a - h) * ((k * a - h * c) * (s * (1 - k) * ((1 + c - k) * (1 - b) - e * (a - h)) + (h * c + a * (1 - k)) * ((1 + c - k) * (1 - t) + s * e))) <
      s * (h * (1 + c - k) * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k))))) ∨
    (1 ≤ k ∧ (a - h) * ((k * a - h * c) * ((1 + c - k) * (1 - t) + s * e)) <
        s * (((1 + c - k) * (k * b + h * e) + e * (k * a - h * c)) * (h * c + a * (1 - k))) ∧
      (k - 1) * (a - h) * ((1 - t) * (k * a - h * c) - s * (h * (1 + e) - k * (1 - b))) <
        (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) * (h * c + a * (1 - k)))

/-- `RegionFar` is the part `m1 > 0` of `RegionFar0`. -/
theorem RegionFar.toF0 {a b h c e k s t : ℝ} (R : RegionFar a b h c e k s t) : RegionFar0 a b h c e k s t :=
  { R.toGuardT with hL := R.hL, hm := R.hm.le, hq := R.hq, h1 := R.h1, hne := R.hne, hx := R.hx, hμ := R.hμ }

end scalar

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

theorem TT_V (N : NF29 x) : TT x a h c e k =
    (h * (1 + c - k)) • (x 3 - x 4) - (a - h) • ((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1)) := by
  unfold TT
  rw [N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module

theorem D_V (N : NF29 x) (L : Lt N a b h c e k s t) : x 2 - x 3 =
    (k - 1) • (x 3 - x 4) - ((1 + c - k) • (x 4 - x 1) + e • (x 5 - x 1)) := by
  rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module

theorem g_x0 (N : NF29 x) (L : Lt N a b h c e k s t) : (1 + c - k) • (x 0 - x 5) =
    TT x a h c e k - ((1 + c - k) * (1 - b) - e * (a - h)) • (x 5 - x 1) := by
  unfold TT
  rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module

theorem hg_x2 (N : NF29 x) (L : Lt N a b h c e k s t) : (h * (1 + c - k)) • (x 2 - x 1) =
    k • TT x a h c e k + ((1 + c - k) * (k * a - h * c)) • (x 4 - x 1) + (e * (k * a - h * (1 + c))) • (x 5 - x 1) := by
  unfold TT
  rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module

/-- **`x2` is below `x3` at `Q`** in the region. -/
theorem belowFT (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionFar0T a b h c e k s t) : ⟪x 2 - x 3, QQ x h k⟫ < 0 := by
  have G := R.toGuardT
  obtain ⟨-, h5, h34⟩ : ⟪x 4 - x 1, TT x a h c e k⟫ ≤ 0 ∧ ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫ := by
    rcases R.hm.lt_or_eq with hm' | hm'
    · exact rowsT' N hN ha2 hb0 L H G (by linarith)
    · obtain ⟨r1, r2, r3⟩ := TieM1Wire.rowsT_m1_eq_zero N hN ha2 hb0 L H G (by linarith)
      exact ⟨r1, r2.le, r3⟩
  have hqP := qP_pos N hN hOB L H G R.hL h34
  have hs1 := sub_pos.2 G.hs
  have hK := H.x0F4
  have hah := sub_pos.2 G.hah
  have hH : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have hg := G.hg
  have hal := G.hal
  have hkh := sub_pos.2 G.hhk
  obtain ⟨hbp, -⟩ := signsP N hOB
  have eB : x 4 - x 6 = (1 - s) • (x 4 - x 1) - t • (x 5 - x 1) := by rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have eC : x 5 - x 6 = (1 - t) • (x 5 - x 1) - s • (x 4 - x 1) := by rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have eV := D_V N L
  have eT := TT_V (a := a) (h := h) (c := c) (e := e) (k := k) N
  have e0 := g_x0 N L
  have e2 := hg_x2 N L
  have eQ := QQ_eq N L
  by_contra hd
  push Not at hd
  set X := x 4 - x 1 with hX
  set Yv := x 5 - x 1 with hYv
  set P := x 3 - x 4 with hP
  set D := x 2 - x 3 with hD
  set T := TT x a h c e k with hT
  have e14 : x 1 - x 4 = -X := by rw [hX]; abel
  have e24 : x 2 - x 4 = D + P := by rw [hD, hP]; abel
  have e20 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 5) - Yv := by rw [hYv]; abel
  have e50 : x 5 - x 0 = -(x 0 - x 5) := by abel
  have e02 : x 0 - x 2 = -(x 2 - x 0) := by abel
  have aYT : ⟪Yv, T⟫ = (h * c + a * (1 - k)) * ⟪Yv, P⟫ + (a - h) * ⟪Yv, D⟫ := by
    rw [hT, TT_eq N L, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have aQ : ⟪D, QQ x h k⟫ = -((k * a - h * c) * ⟪X, D⟫) + (k * b + h * e) * ⟪Yv, D⟫ := by
    rw [eQ, e14, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right, real_inner_comm X D, real_inner_comm Yv D]; ring
  have aQP : ⟪QQ x h k, P⟫ = -((k * a - h * c) * ⟪X, P⟫) + (k * b + h * e) * ⟪Yv, P⟫ := by
    rw [eQ, e14, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_neg_left]; ring
  have aBP : ⟪x 4 - x 6, P⟫ = (1 - s) * ⟪X, P⟫ - t * ⟪Yv, P⟫ := by rw [eB, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have aCP : ⟪x 5 - x 6, P⟫ = (1 - t) * ⟪Yv, P⟫ - s * ⟪X, P⟫ := by rw [eC, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have aBD : ⟪x 4 - x 6, D⟫ = (1 - s) * ⟪X, D⟫ - t * ⟪Yv, D⟫ := by rw [eB, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have aCD : ⟪x 5 - x 6, D⟫ = (1 - t) * ⟪Yv, D⟫ - s * ⟪X, D⟫ := by rw [eC, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have aPT : ⟪P, T⟫ = h * (1 + c - k) * ⟪P, P⟫ - (a - h) * ((1 + c - k) * ⟪X, P⟫ + e * ⟪Yv, P⟫) := by
    rw [eT, inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm X P, real_inner_comm Yv P]
  have aPD : ⟪P, D⟫ = (k - 1) * ⟪P, P⟫ - ((1 + c - k) * ⟪X, P⟫ + e * ⟪Yv, P⟫) := by
    rw [eV, inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm X P, real_inner_comm Yv P]
  have aDD : ⟪D, D⟫ = (k - 1) * ⟪P, D⟫ - ((1 + c - k) * ⟪X, D⟫ + e * ⟪Yv, D⟫) := by
    nth_rewrite 1 [eV]
    rw [inner_sub_left, real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have a0 : ∀ z, (1 + c - k) * ⟪x 0 - x 5, z⟫ = ⟪T, z⟫ - ((1 + c - k) * (1 - b) - e * (a - h)) * ⟪Yv, z⟫ := by
    intro z; rw [← real_inner_smul_left, e0, inner_sub_left, real_inner_smul_left]
  have a2 : ∀ z, h * (1 + c - k) * ⟪x 2 - x 1, z⟫ =
      k * ⟪T, z⟫ + (1 + c - k) * (k * a - h * c) * ⟪X, z⟫ + e * (k * a - h * (1 + c)) * ⟪Yv, z⟫ := by
    intro z; rw [← real_inner_smul_left, e2, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  -- the sign of `⟪Y, P⟫`
  have hYP : 0 < ⟪Yv, P⟫ := by
    by_contra hn
    push Not at hn
    have i1 : 0 < (k * a - h * c) * -⟪X, P⟫ := by linarith [mul_nonneg hH.le (neg_nonneg.2 hn)]
    have i2 := pos_of_mul_pos_right i1 hK.le
    linarith [mul_pos hs1 i2, mul_nonneg H.ht.le (neg_nonneg.2 hn)]
  have f1 : (h * c + a * (1 - k)) * ⟪Yv, P⟫ ≤ (a - h) * -⟪Yv, D⟫ := by linarith
  have hdY : 0 < -⟪Yv, D⟫ := pos_of_mul_pos_right ((mul_pos hal hYP).trans_le f1) hah.le
  have f2 : (k * b + h * e) * -⟪Yv, D⟫ ≤ (k * a - h * c) * -⟪X, D⟫ := by linarith
  have hdX : 0 < -⟪X, D⟫ := pos_of_mul_pos_right ((mul_pos hH hdY).trans_le f2) hK.le
  have hBD : 0 < ⟪x 4 - x 6, D⟫ := by rw [aBD]; linarith [mul_pos hs1 hdX, mul_pos H.ht hdY]
  have hCD' : (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) * -⟪Yv, D⟫ ≤ (k * a - h * c) * ⟪x 5 - x 6, D⟫ := by
    rw [aCD]; linarith [mul_le_mul_of_nonneg_left f2 H.hs.le]
  have hCD : 0 < ⟪x 5 - x 6, D⟫ := pos_of_mul_pos_right ((mul_pos R.hL hdY).trans_le hCD') hK.le
  -- the exchange at `P`
  have ex := PRows.exchange2 N hN hOB (by linarith [L.ha, L.hh, G.hah])
    (by have := G.hHM; rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk] at this; linarith)
  rw [← hP] at ex
  have b0 := a0 P
  have b2 := a2 P
  have b20 : ⟪x 2 - x 0, P⟫ = ⟪x 2 - x 1, P⟫ - ⟪x 0 - x 5, P⟫ - ⟪Yv, P⟫ := by rw [e20, inner_sub_left, inner_sub_left]
  rw [e02, e50, inner_neg_left, inner_neg_left] at ex
  rw [real_inner_comm P T] at b0 b2
  have hhg := mul_pos H.hh hg
  have hm := R.hm
  set yP := ⟪Yv, P⟫
  set xP := ⟪X, P⟫
  set yD := ⟪Yv, D⟫
  set xD := ⟪X, D⟫
  set tP := ⟪P, T⟫
  set K := k * a - h * c with hKd
  set Hh := k * b + h * e with hHd
  set g := 1 + c - k with hgd
  set al := h * c + a * (1 - k) with hald
  set m1 := g * (1 - b) - e * (a - h) with hm1
  set ka := h * (1 + e) - k * (1 - b) with hka
  have hW : (g * Hh + e * K) * (al * yP) ≤ K * (a - h) * (g * -xD + e * -yD) := by
    have i1 := mul_le_mul_of_nonneg_left f2 (mul_pos hah hg).le
    have i2 := mul_le_mul_of_nonneg_left f1 (add_pos (mul_pos hg hH) (mul_pos H.he hK)).le
    linarith
  have cas : ((1 - t) * K ≤ s * ka ∧ ⟪x 5 - x 6, P⟫ ≤ 0 ∧ m1 * yP ≤ tP ∧ (k - h) * tP + g * K * xP ≤ (g * ka + (k - h) * m1) * yP) ∨
      (s * ka ≤ (1 - t) * K ∧ tP ≤ m1 * yP ∧ s * xP ≤ (1 - t) * yP ∧ ka * yP ≤ K * xP) := by
    have idk : h * (g - m1) - e * (k * a - h * (1 + c)) = g * ka + (k - h) * m1 := by rw [hm1, hka, hgd]; ring
    rcases ex with ⟨x1, x2, x3⟩ | ⟨x1, x2, x3⟩
    · right
      have i1 : tP ≤ m1 * yP := by linarith [mul_nonneg hg.le (neg_nonneg.2 x2)]
      have i2 : s * xP ≤ (1 - t) * yP := by linarith
      have i3 : g * (ka * yP) ≤ g * (K * xP) := by
        have j1 := mul_nonneg hhg.le (show 0 ≤ ⟪x 2 - x 0, P⟫ by linarith)
        rw [b20] at j1
        linarith [mul_le_mul_of_nonneg_left i1 hkh.le, congrArg (fun z => z * yP) idk, congrArg (fun z => h * z) b0]
      have i4 := le_of_mul_le_mul_left i3 hg
      refine ⟨?_, i1, i2, i4⟩
      refine le_of_mul_le_mul_right (a := yP) ?_ hYP
      linarith [mul_le_mul_of_nonneg_left i4 H.hs.le, mul_le_mul_of_nonneg_left i2 hK.le]
    · left
      have i1 : m1 * yP ≤ tP := by linarith [mul_nonneg hg.le (show 0 ≤ ⟪x 0 - x 5, P⟫ by linarith)]
      have i2 : (1 - t) * yP ≤ s * xP := by linarith
      have i5 : (k - h) * tP + g * K * xP ≤ (g * ka + (k - h) * m1) * yP := by
        have j1 := mul_nonneg hhg.le (neg_nonneg.2 x2)
        rw [b20] at j1
        linarith [congrArg (fun z => z * yP) idk, congrArg (fun z => h * z) b0]
      have i3 : g * (K * xP) ≤ g * (ka * yP) := by linarith [mul_le_mul_of_nonneg_left i1 hkh.le]
      have i4 := le_of_mul_le_mul_left i3 hg
      refine ⟨?_, x1, i1, i5⟩
      refine le_of_mul_le_mul_right (a := yP) ?_ hYP
      linarith [mul_le_mul_of_nonneg_left i4 H.hs.le, mul_le_mul_of_nonneg_left i2 hK.le]
  have hKa := mul_pos hK hah
  have idD : h * g * ⟪D + P, D⟫ = h * g * (g * -xD + e * -yD) - k * (1 - k) * tP - k * al * (g * xP + e * yP) := by
    rw [inner_add_left, aDD, aPD, aPT, hald, hgd]; ring
  have hq' : (1 - k) * K - al * (k - h) ≤ 0 := by
    have : (1 - k) * K - al * (k - h) = h * (a * (1 - k) - c * (1 - h)) := by rw [hKd, hald]; ring
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos H.hh.le R.hq
  have h4' := sub_nonneg.2 G.h4
  rcases lt_or_ge k 1 with hk1 | hk1
  · -- `k < 1`: the pentagon at `D`
    have main : 0 < ⟪D + P, D⟫ := by
      refine pos_of_mul_pos_right (a := K * (a - h) * (h * g)) ?_ (mul_pos hKa hhg).le
      have i0 := mul_le_mul_of_nonneg_left hW hhg.le
      have kah := mul_pos H.hk hah
      rcases cas with ⟨o, -, i1, i2⟩ | ⟨o, i1, i2, -⟩
      · rcases R.hx o with ⟨-, E⟩ | ⟨hk, -⟩
        · have j1 := mul_le_mul_of_nonneg_left i2 hal.le
          have j2 := mul_nonneg (neg_nonneg.2 hq') (sub_nonneg.2 i1)
          have j3 := mul_pos (sub_pos.2 E) hYP
          have j4 := mul_le_mul_of_nonneg_left (show (1 - k) * K * tP + al * (g * K * xP) ≤ (al * (g * ka) + (1 - k) * K * m1) * yP by linarith) kah.le
          linarith [congrArg (fun z => K * (a - h) * z) idD]
        · linarith
      · rcases R.hμ o with ⟨-, E⟩ | ⟨hk, -⟩
        · have j1 := mul_le_mul_of_nonneg_left i1 (mul_pos (mul_pos H.hs (sub_pos.2 hk1)) hK).le
          have j2 := mul_le_mul_of_nonneg_left i2 (mul_pos (mul_pos hal hg) hK).le
          have j3 := mul_pos (sub_pos.2 E) hYP
          have j4 := mul_le_mul_of_nonneg_left (add_le_add j1 j2) kah.le
          refine pos_of_mul_pos_right (a := s) ?_ H.hs.le
          linarith [congrArg (fun z => s * (K * (a - h)) * z) idD, mul_le_mul_of_nonneg_left i0 H.hs.le]
        · linarith
    have hTD : 0 < ⟪T, D⟫ := by
      refine pos_of_mul_pos_right (a := k) ?_ H.hk.le
      have e21 : ⟪x 2 - x 1, D⟫ = ⟪D + P, D⟫ + xD := by rw [← e24, show x 2 - x 1 = (x 2 - x 4) + X by rw [hX]; abel, inner_add_left]
      have := a2 D
      rw [e21] at this
      have j1 := mul_nonneg h4' (add_pos (mul_pos hg hdX) (mul_pos H.he hdY)).le
      rw [hKd, hgd] at *
      linarith [mul_pos hhg main]
    have h05 : 0 < ⟪x 0 - x 5, D⟫ := by
      refine pos_of_mul_pos_right (a := g) ?_ hg.le
      rw [a0 D]; linarith [mul_nonneg hm hdY.le]
    have := Far.row_D N hN L hg (by linarith) hk1 hBD hCD h05
    rw [e24] at this
    linarith
  · -- `1 ≤ k`: the pentagon at `-V`
    set Rn := -(g • X + e • Yv) with hRn
    have hk0 := sub_nonneg.2 hk1
    have eR : Rn = D - (k - 1) • P := by rw [hRn, eV]; abel
    have aR : ∀ z, ⟪z, Rn⟫ = ⟪z, D⟫ - (k - 1) * ⟪z, P⟫ := by intro z; rw [eR, inner_sub_right, real_inner_smul_right]
    have idR : ⟪D + P, Rn⟫ = (g * -xD + e * -yD) - (g * xP + e * yP) := by
      rw [aR, inner_add_left, inner_add_left, aDD, real_inner_comm P D, aPD]; ring
    have main : 0 < ⟪D + P, Rn⟫ := by
      refine pos_of_mul_pos_right (a := K * (a - h)) ?_ hKa.le
      rcases cas with ⟨o, -, i1, i2⟩ | ⟨o, i1, i2, -⟩
      · rcases R.hx o with ⟨hk, -⟩ | ⟨-, E⟩
        · linarith
        · have j1 : g * K * xP ≤ g * ka * yP := by linarith [mul_le_mul_of_nonneg_left i1 hkh.le]
          rw [idR]; linarith [mul_le_mul_of_nonneg_left j1 hah.le, mul_pos (sub_pos.2 E) hYP]
      · rcases R.hμ o with ⟨hk, -⟩ | ⟨-, E, -⟩
        · linarith
        · refine pos_of_mul_pos_right (a := s) ?_ H.hs.le
          rw [idR]; linarith [mul_le_mul_of_nonneg_left i2 (mul_pos hKa hg).le, mul_pos (sub_pos.2 E) hYP, mul_le_mul_of_nonneg_left hW H.hs.le]
    have hBR : 0 < ⟪x 4 - x 6, Rn⟫ := by rw [aR]; linarith [mul_nonneg hk0 (neg_pos.2 hbp).le]
    have hCR : 0 < ⟪x 5 - x 6, Rn⟫ := by
      rw [aR]
      rcases cas with ⟨o, i0, -, -⟩ | ⟨o, -, -, i3⟩
      · linarith [mul_nonneg hk0 (neg_nonneg.2 i0)]
      · rcases R.hμ o with ⟨hk, -⟩ | ⟨-, -, E⟩
        · linarith
        · refine pos_of_mul_pos_right (a := K * (a - h)) ?_ hKa.le
          linarith [mul_pos (sub_pos.2 E) hYP, mul_le_mul_of_nonneg_left f1 R.hL.le, mul_le_mul_of_nonneg_left hCD' hah.le,
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left i3 H.hs.le) (mul_nonneg hk0 hah.le), congrArg (fun z => (k - 1) * (a - h) * K * z) aCP]
    have hTR : 0 < ⟪T, Rn⟫ := by
      refine pos_of_mul_pos_right (a := k) ?_ H.hk.le
      have e21 : ⟪x 2 - x 1, Rn⟫ = ⟪D + P, Rn⟫ + ⟪X, Rn⟫ := by rw [← e24, show x 2 - x 1 = (x 2 - x 4) + X by rw [hX]; abel, inner_add_left]
      have := a2 Rn
      rw [e21] at this
      have j0 : ⟪Rn, Rn⟫ = -(g * ⟪X, Rn⟫ + e * ⟪Yv, Rn⟫) := by
        nth_rewrite 1 [hRn]; rw [inner_neg_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have j1 := mul_nonneg h4' (real_inner_self_nonneg (x := Rn))
      rw [j0] at j1
      linarith [mul_pos hhg main, congrArg (fun z => (k * a - h * (1 + c)) * z) j0]
    have h05 : 0 < ⟪x 0 - x 5, Rn⟫ := by
      refine pos_of_mul_pos_right (a := g) ?_ hg.le
      rw [a0 Rn, aR Yv]; linarith [mul_nonneg hm hdY.le, mul_nonneg hm (mul_nonneg hk0 hYP.le)]
    have := Far.row_R N hN L H G.ht1 hg R.h1 hk1 hBR hCR h05
    rw [e24] at this
    linarith

/-- **`x2` is below `x3` at `Q`** in the region. -/
theorem belowF (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionFar0 a b h c e k s t) : ⟪x 2 - x 3, QQ x h k⟫ < 0 :=
  belowFT N hN hOB ha2 hb0 L H { R.toGuardT with hL := R.hL, hm := R.hm, hq := R.hq, h1 := R.h1, hx := R.hx, hμ := R.hμ }

/-- **No Nopert in the region `RegionFar`.** -/
theorem far0_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionFar0 a b h c e k s t) : False :=
  endgame N hN hOB ha2 hb0 L H (add_pos (mul_pos H.ht H.x0F4) (mul_pos (sub_pos.2 R.hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he))))
    R.ht1 R.hg R.hhk R.hL (belowF N hN hOB ha2 hb0 L H R) (Or.inr ⟨R.hne, hF0_of H R.h1 R.hhk R.hq⟩)

theorem far_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionFar a b h c e k s t) : False :=
  endgame N hN hOB ha2 hb0 L H (add_pos (mul_pos H.ht H.x0F4) (mul_pos (sub_pos.2 R.hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he))))
    R.ht1 R.hg R.hhk R.hL (belowF N hN hOB ha2 hb0 L H R.toF0) (Or.inr ⟨R.hne, hF0_of H R.h1 R.hhk R.hq⟩)

/-- `RegionFar` in the letters of the normal form. -/
def RegionFarN (N : NF29 x) : Prop := RegionFar (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionFar_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) : ¬ RegionFarN N :=
  fun R => far_false N hN hOB ha2 hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N ha2 hb0) R

end geom

end Minimality.H29.FarRegion
