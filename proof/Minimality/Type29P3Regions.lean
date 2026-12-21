module

public import Minimality.Type29PlanarRegion
public import Minimality.Type29FarRegion
public import Minimality.Type29WallM
public import Minimality.Type29OrdStrict
public import Minimality.Type29EndgameTie

/-!
# Type 29, P3 replay: the far and planar regions and wall M without the tie guard `t c ≠ s e`

Copies of `FarRegion.belowF`, `PlanarRegion.belowP` with the field `hne` deleted from the regions
(A206 section 3: neither below-theorem uses it); the final endgame call becomes `EndgameTie.endgame'`.
`WallM.wallMT_of`: `m1 > 0` on the main side with no tie and no `m1` guard (A206 section 3, `m1 ≤ 0` case).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.FarRegion
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell
open Minimality.H29.ChamberJ

section scalar
variable {a b h c e k s t : ℝ}

/-- The shape condition: `E_x` if `(1 - t)/s ≤ κ/K`, `E_μ` if `κ/K ≤ (1 - t)/s`; for `k < 1` and for `1 ≤ k`. -/
structure RegionFarT (a b h c e k s t : ℝ) : Prop extends GuardT a b h c e k s t where
  hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hm : 0 < (1 + c - k) * (1 - b) - e * (a - h)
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

/-- `RegionFarT` is the part `m1 > 0` of `RegionFar0T`. -/
theorem RegionFarT.toF0T {a b h c e k s t : ℝ} (R : RegionFarT a b h c e k s t) : RegionFar0T a b h c e k s t :=
  { R.toGuardT with hL := R.hL, hm := R.hm.le, hq := R.hq, h1 := R.h1, hx := R.hx, hμ := R.hμ }

end scalar

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}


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

theorem farT_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionFarT a b h c e k s t) : False :=
  EndgameTie.endgame' N hN hOB ha2 hb0 L H (add_pos (mul_pos H.ht H.x0F4) (mul_pos (sub_pos.2 R.hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he))))
    R.ht1 R.hg R.hhk R.hL (belowFT N hN hOB ha2 hb0 L H R.toF0T) (Or.inr (hF0_of H R.h1 R.hhk R.hq))

/-- `RegionFarT` in the letters of the normal form. -/
def RegionFarNT (N : NF29 x) : Prop := RegionFarT (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionFarT_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) : ¬ RegionFarNT N :=
  fun R => farT_false N hN hOB ha2 hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N ha2 hb0) R

end geom

end Minimality.H29.FarRegion

namespace Minimality.H29.PlanarRegion
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell
open Minimality.H29.ChamberJ Minimality.H29.FarRegion Minimality.H29.MoveRegion

section scalar
variable {a b h c e k s t : ℝ}

/-- The region. -/
structure RegionPlanarT (a b h c e k s t : ℝ) : Prop extends GuardT a b h c e k s t where
  hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hm : 0 < (1 + c - k) * (1 - b) - e * (a - h)
  hq : a * (1 - k) - c * (1 - h) < 0
  h1 : h ≤ 1
  hka : 0 < h * (1 + e) - k * (1 - b)
  pos : ∀ ν v : ℝ, 0 ≤ ν → a * ν < b → s * ν + t ≤ v → (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
    c * ((1 - b - h * v + a * ν) * (b - a * ν)) < a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v))
  neg : ∀ ν v : ℝ, ν ≤ 0 → s * ν + t ≤ v → (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
    c * ((1 - b - h * v + a * ν) * (b - a * ν)) + a * (h * c + a * (1 - k)) * (ν * (e + c * ν - k * v)) <
      a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v))

/-- `RegionPlanarT` with `m1 ≥ 0` (the case `m1 = 0` uses Hydrogen's `TieM1Wire` lemmas, HT480d). -/
structure RegionPlanar0T (a b h c e k s t : ℝ) : Prop extends GuardT a b h c e k s t where
  hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hm : 0 ≤ (1 + c - k) * (1 - b) - e * (a - h)
  hq : a * (1 - k) - c * (1 - h) < 0
  h1 : h ≤ 1
  hka : 0 < h * (1 + e) - k * (1 - b)
  pos : ∀ ν v : ℝ, 0 ≤ ν → a * ν < b → s * ν + t ≤ v → (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
    c * ((1 - b - h * v + a * ν) * (b - a * ν)) < a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v))
  neg : ∀ ν v : ℝ, ν ≤ 0 → s * ν + t ≤ v → (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
    c * ((1 - b - h * v + a * ν) * (b - a * ν)) + a * (h * c + a * (1 - k)) * (ν * (e + c * ν - k * v)) <
      a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v))

/-- `RegionPlanarT` is the part `m1 > 0` of `RegionPlanar0T`. -/
theorem RegionPlanarT.toP0T {a b h c e k s t : ℝ} (R : RegionPlanarT a b h c e k s t) : RegionPlanar0T a b h c e k s t :=
  { R.toGuardT with hL := R.hL, hm := R.hm.le, hq := R.hq, h1 := R.h1, hka := R.hka, pos := R.pos, neg := R.neg }

end scalar

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}


set_option maxHeartbeats 800000 in
/-- **`x2` is below `x3` at `Q`** in the region. -/
theorem belowPT (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionPlanar0T a b h c e k s t) : ⟪x 2 - x 3, QQ x h k⟫ < 0 := by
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
  set yD := ⟪Yv, D⟫ with hyD
  set xD := ⟪X, D⟫ with hxD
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
  -- `0 < ⟪X, P⟫` in both cases of the exchange
  have hxP : 0 < xP := by
    rcases cas with ⟨-, o1, -, -⟩ | ⟨-, -, -, o1⟩
    · exact pos_of_mul_pos_right ((mul_pos (sub_pos.2 G.ht1) hYP).trans_le (show (1 - t) * yP ≤ s * xP by linarith)) H.hs.le
    · exact pos_of_mul_pos_right ((mul_pos R.hka hYP).trans_le o1) hK.le
  have hyy : 0 < ⟪Yv, Yv⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hdet : 0 < ⟪X, X⟫ * ⟪Yv, Yv⟫ - ⟪X, Yv⟫ ^ 2 := by
    by_contra hcon
    push Not at hcon
    have hZ : ⟪⟪Yv, Yv⟫ • X - ⟪X, Yv⟫ • Yv, ⟪Yv, Yv⟫ • X - ⟪X, Yv⟫ • Yv⟫ = ⟪Yv, Yv⟫ * (⟪X, X⟫ * ⟪Yv, Yv⟫ - ⟪X, Yv⟫ ^ 2) := by
      simp only [inner_sub_left (_ • _) (_ • _), inner_sub_right _ (_ • _) (_ • _), real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm X Yv]; ring
    have hZ0 : ⟪Yv, Yv⟫ • X - ⟪X, Yv⟫ • Yv = 0 := by
      rw [← real_inner_self_nonpos, hZ]; exact mul_nonpos_of_nonneg_of_nonpos hyy.le hcon
    have q0 : ⟪(s0x_fac29 N.facets).N 1, Yv⟫ = 0 := edge_zero (s0x_fac29 N.facets) 1 (by decide) (by decide)
    have q1 : ⟪(s0x_fac29 N.facets).N 1, X⟫ < 0 := edge_neg (s0x_fac29 N.facets) 1 (by decide) (by decide)
    have q2 := congrArg (fun y => ⟪(s0x_fac29 N.facets).N 1, y⟫) hZ0
    simp only [inner_sub_right _ (_ • _) (_ • _), real_inner_smul_right, inner_zero_right, q0] at q2
    linarith [mul_neg_of_pos_of_neg hyy q1]
  have hCY : 0 < ⟪x 5 - x 6, Yv⟫ := by
    have hcc : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    have eSY : (s + t - 1) • Yv = (s - 1) • (x 5 - x 6) - s • (x 4 - x 6) := by rw [eB, eC]; module
    have f := congrArg (fun y => ⟪x 5 - x 6, y⟫) eSY
    simp only [inner_sub_right _ (_ • _) (_ • _), real_inner_smul_right] at f
    refine pos_of_mul_pos_right (a := s + t - 1) ?_ (by linarith [H.hst])
    rw [f, real_inner_comm (x 4 - x 6) (x 5 - x 6)]
    linarith [mul_pos hs1 hcc, mul_nonneg H.hs.le (neg_nonneg.2 hOB.2.2)]
  have uy := rowUY N hN L hs1 hg R.hq hCY (by rw [← hD, ← hYv, real_inner_comm Yv D]; linarith)
  -- the normalised letters
  set Z := x 3 - x 1 with hZd
  have eP : P = Z - X := by rw [hP, hZd, hX]; abel
  have hy0 := hyy.ne'
  obtain ⟨ν, hν⟩ : ∃ z, ⟪X, Yv⟫ = ⟪Yv, Yv⟫ * z := ⟨_, (mul_div_cancel₀ _ hy0).symm⟩
  obtain ⟨v, hv⟩ : ∃ z, ⟪Z, Yv⟫ = ⟪Yv, Yv⟫ * z := ⟨_, (mul_div_cancel₀ _ hy0).symm⟩
  obtain ⟨xx, hxx⟩ : ∃ z, ⟪X, X⟫ = ⟪Yv, Yv⟫ * z := ⟨_, (mul_div_cancel₀ _ hy0).symm⟩
  obtain ⟨zx, hzx⟩ : ∃ z, ⟪Z, X⟫ = ⟪Yv, Yv⟫ * z := ⟨_, (mul_div_cancel₀ _ hy0).symm⟩
  obtain ⟨ξ, hξ⟩ : ∃ z, xx = ν ^ 2 + z := ⟨xx - ν ^ 2, by ring⟩
  obtain ⟨A, hA⟩ : ∃ z, zx = ν * v + z := ⟨zx - ν * v, by ring⟩
  rw [hξ] at hxx
  rw [hA] at hzx
  have hν' : ⟪Yv, X⟫ = ⟪Yv, Yv⟫ * ν := by rw [real_inner_comm]; exact hν
  have hξ0 : 0 < ξ := by
    refine pos_of_mul_pos_right (a := ⟪Yv, Yv⟫ * ⟪Yv, Yv⟫) ?_ (mul_pos hyy hyy).le
    rw [hxx, hν] at hdet; linarith
  set yy := ⟪Yv, Yv⟫ with hyyd
  have sc : ∀ {p q : ℝ}, yy * p ≤ yy * q → p ≤ q := fun h => le_of_mul_le_mul_left h hyy
  have kYP : yP = yy * (v - ν) := by
    rw [show yP = ⟪P, Yv⟫ from real_inner_comm P Yv, eP, inner_sub_left, hv, hν]; ring
  have kXP : xP = yy * (ν * v + A - (ν ^ 2 + ξ)) := by
    rw [show xP = ⟪P, X⟫ from real_inner_comm P X, eP, inner_sub_left, hzx, hxx]; ring
  have kYD : yD = -(yy * (e + c * ν + (1 - k) * v)) := by
    rw [hyD, eV, inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hν',
      show ⟪Yv, P⟫ = yy * (v - ν) from kYP, ← hyyd]; ring
  have kXD : xD = -(yy * (ν * (e + c * ν + (1 - k) * v) + (c * ξ - (k - 1) * A))) := by
    rw [hxD, eV, inner_sub_right, real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, hν, hxx,
      show ⟪X, P⟫ = yy * (ν * v + A - (ν ^ 2 + ξ)) from kXP]; ring
  have YT : (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) := by
    refine sc ?_
    rw [kYP, kYD] at f1; linarith
  have DQ : (k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v) ≤ (k * a - h * c) * (c * ξ - (k - 1) * A) := by
    refine sc ?_
    rw [kYD, kXD] at f2; linarith
  have UY : s * ν + t ≤ v := by
    refine sc ?_
    have e6 : x 3 - x 6 = Z - s • X - t • Yv := by rw [hZd, hX, hYv, L.hs, L.ht, N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
    rw [e6, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hv, hν, ← hyyd] at uy; linarith
  have hy1 : 0 ≤ 1 - b - h * v + a * ν := nonneg_of_mul_nonneg_right (a := 1 + c - k) (by linarith) hg
  -- the view at `x0 - x5`
  have E : a * (a * ξ - h * A) ≤ (1 - b - h * v + a * ν) * (b - a * ν) := by
    have e05 : x 0 - x 5 = h • Z - a • X - (1 - b) • Yv := by
      rw [hZd, hX, hYv, L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have e01 : x 0 - x 1 = (x 0 - x 5) + Yv := by rw [hYv]; abel
    have e30 : x 3 - x 0 = Z - (x 0 - x 5) - Yv := by rw [hZd, hYv]; abel
    have wX : ⟪X, x 0 - x 5⟫ = yy * (h * (ν * v + A) - a * (ν ^ 2 + ξ) - (1 - b) * ν) := by
      rw [e05, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm Z X, hzx, hxx, hν]; ring
    have wY : ⟪Yv, x 0 - x 5⟫ = -(yy * (1 - b - h * v + a * ν)) := by
      rw [e05, inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm Z Yv, hv, hν', ← hyyd]; ring
    have r : 0 ≤ ⟪x 4 - x 1, x 0 - x 5⟫ ∨ ⟪x 0 - x 1, x 0 - x 5⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 0, x 0 - x 5⟫ := by
      rcases hm.lt_or_eq with hm' | hm'
      · have g4 : h * e < k * (1 - b) := by
          refine lt_of_mul_lt_mul_left (a := g) ?_ hg.le
          linarith [mul_pos H.hk hm', mul_nonneg H.he.le (sub_nonneg.2 G.h4)]
        have hy1s : 0 < 1 - b - h * v + a * ν := pos_of_mul_pos_right (a := 1 + c - k) (by linarith) hg.le
        exact rowE N hN L hs1.le H.ht g4 hm' (by rw [← hYv, wY]; linarith [mul_pos hyy hy1s])
      · have hgb : g * (1 - b) = e * (a - h) := by linarith
        have id4 : g * (k * (1 - b) - h * e) = k * (g * (1 - b) - e * (a - h)) + e * (k * a - h * (1 + c)) := by
          rw [hgd]; ring
        have g4 : h * e ≤ k * (1 - b) := by
          have h0 : 0 ≤ g * (k * (1 - b) - h * e) := by
            rw [id4, hgb, sub_self, mul_zero, zero_add]; exact mul_nonneg H.he.le (sub_nonneg.2 G.h4)
          linarith [nonneg_of_mul_nonneg_right h0 hg]
        have k7 : (s - 1) * e < t * g := by rw [hgd]; linarith [H.x2F7]
        have g7 : (s - 1) * (1 - b) < t * (a - h) := by
          have i1 : (s - 1) * (1 - b) * g = (s - 1) * e * (a - h) := by rw [mul_assoc (s - 1), mul_comm (1 - b), hgb]; ring
          have i2 := mul_lt_mul_of_pos_right k7 (sub_pos.2 G.hah)
          have i3 : (s - 1) * (1 - b) * g < t * (a - h) * g := by rw [i1]; linarith
          exact lt_of_mul_lt_mul_right i3 hg.le
        exact TieM1Wire.rowE_m1_eq_zero N hN L g4 hm g7
    have key : 0 ≤ a * ⟪X, x 0 - x 5⟫ - b * ⟪Yv, x 0 - x 5⟫ := by
      rcases r with r | ⟨r1, r2⟩
      · rw [wY]; linarith [mul_nonneg H.ha.le r, mul_nonneg H.hb.le (mul_nonneg hyy.le hy1)]
      · have e' := congrArg (fun y => ⟪y, x 0 - x 5⟫) e05
        simp only [inner_sub_left (_ • _) (_ • _), inner_sub_left (_ - _) (_ • _), real_inner_smul_left] at e'
        rw [e01, inner_add_left] at r1
        rw [e30, inner_sub_left, inner_sub_left] at r2
        linarith [mul_nonneg H.hh.le r2, mul_nonneg (sub_nonneg.2 R.h1) (neg_nonneg.2 r1)]
    rw [wX, wY] at key
    refine sc ?_; linarith
  -- the moving view
  have a21 : ∀ z, ⟪x 2 - x 1, z⟫ = k * ⟪Z, z⟫ - c * ⟪X, z⟫ - e * ⟪Yv, z⟫ := by
    intro z
    rw [show x 2 - x 1 = k • Z - c • X - e • Yv by rw [hZd, hX, hYv, L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module,
      inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have S1 : 0 < ν → k * A ≤ c * ξ := by
    intro h0
    by_contra hcon
    push Not at hcon
    have hA0 : 0 < A := pos_of_mul_pos_right ((mul_pos H.hc hξ0).trans hcon) H.hk.le
    have aW : ∀ z, ⟪z, ν • Yv - (1 : ℝ) • X⟫ = ν * ⟪z, Yv⟫ - ⟪z, X⟫ := by
      intro z; rw [inner_sub_right, real_inner_smul_right, one_smul]
    have hsν : s * ν < (1 - t) * 1 := by
      have e5 : x 5 - x 6 = (1 - t) • Yv - s • X := eC
      rw [e5, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hν, ← hyyd] at hCY
      refine lt_of_mul_lt_mul_left (a := yy) ?_ hyy.le; linarith
    have := rowW N hN L H G.hs hg R.h1 R.hq.le R.hL one_pos h0.le hsν (by rw [aW, hν', ← hyyd]; linarith)
      (by rw [aW, hν, hxx]; linarith [mul_pos hyy hξ0]) (by rw [aW, hv, hzx]; linarith [mul_pos hyy hA0])
    rw [a21, aW, aW, aW, hv, hzx, hν, hxx, hν', ← hyyd] at this
    linarith [mul_lt_mul_of_pos_left hcon hyy]
  have S2 : ν ≤ 0 → k * A ≤ c * ξ + ν * (e + c * ν - k * v) := by
    intro h0
    have aW : ∀ z, ⟪z, (0 : ℝ) • Yv - (1 : ℝ) • X⟫ = -⟪z, X⟫ := by
      intro z; rw [zero_smul, one_smul, zero_sub, inner_neg_right]
    have := rowW N hN L H G.hs hg R.h1 R.hq.le R.hL (a' := 1) (b' := 0) one_pos le_rfl (by linarith [G.ht1])
      (by rw [aW, hν']; linarith [mul_nonneg hyy.le (neg_nonneg.2 h0)])
      (by rw [aW, hxx]; linarith [mul_pos hyy hξ0, mul_nonneg hyy.le (sq_nonneg ν)])
      (by rw [aW, hzx]; linarith [mul_pos hyy hξ0, mul_nonneg hyy.le (sq_nonneg ν)])
    rw [a21, aW, aW, aW, hzx, hxx, hν'] at this
    refine sc ?_; linarith
  rcases R.hm.lt_or_eq with hm' | hm'
  · exact planar H.ha H.hh H.hc H.hk G.hg H.x0F4 G.hal hm' hξ0 E DQ S1 S2 UY YT R.pos R.neg
  · exact TieM1Wire.planar_m1_eq_zero H.ha H.hh H.hc H.hk G.hg H.x0F4 G.hal (by linarith) hξ0 E DQ S1 S2 UY YT R.pos R.neg

/-- **No Nopert in the region `RegionPlanar`.** -/

theorem planarT_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionPlanarT a b h c e k s t) : False :=
  EndgameTie.endgame' N hN hOB ha2 hb0 L H (add_pos (mul_pos H.ht H.x0F4) (mul_pos (sub_pos.2 R.hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he))))
    R.ht1 R.hg R.hhk R.hL (belowPT N hN hOB ha2 hb0 L H R.toP0T) (Or.inr (hF0_of H R.h1 R.hhk R.hq.le))

/-- `RegionPlanarT` in the letters of the normal form. -/
def RegionPlanarNT (N : NF29 x) : Prop := RegionPlanarT (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionPlanarT_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) : ¬ RegionPlanarNT N :=
  fun R => planarT_false N hN hOB ha2 hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N ha2 hb0) R

end geom

end Minimality.H29.PlanarRegion

namespace Minimality.H29.WallM
open Minimality.H29.Edge34 Minimality.H29.Transport Minimality.H29.WallOrd

variable {x : Fin 7 → ℝ³}

/-- **Wall M without guards**: `m1 > 0` on the main side given `k ≤ c`, `h (1 + c) ≤ k a`, `u ≥ 0`
(no tie `t c ≠ s e`, no `m1 ≠ 0`; the `m1 ≤ 0` case of A206 section 3 via `EndgameTie.endgame'`). -/
def WallMNT (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    N.h2 ≤ -N.a2 → N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) →
          (1 + -N.a2 - N.h2) * (N.b0 - 1) + -N.b2 * (-N.a0 - N.h0) < 0

theorem wallMT_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N) : WallMNT N := by
  intro hs hq hJ hck h4 hu
  by_contra hm
  push Not at hm
  have H := cvx_of N hD.ha2 hD.hb0
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := _root_.Minimality.H29.Edge34.hk_of H h1 hq
  have hah := hA.ha (by linarith) hhk
  have hHM := hMH hs.le (by linarith) hhk
  have o := (hOS hs.le hq hJ).le
  have hp := ord_pos H ht hhk o
  have G : GuardT (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t :=
    ⟨hs, ht, by linarith, hhk, hah, by linarith [hHM, mul_comm N.b0 N.h2], hck, h4, by linarith, hu⟩
  obtain ⟨h0, h4', h34⟩ := rowsT N hN hD.ha2 hD.hb0 L H G hm
  exact EndgameTie.endgame' N hN hD.hOB hD.ha2 hD.hb0 L H
    (add_pos (mul_pos H.ht H.x0F4) (mul_pos (sub_pos.2 hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he))))
    ht G.hg hhk hp.2 (below N L G (qP_pos N hN hD.hOB L H G hp.2 h34) (qT_of N L H G h0 h4' h34))
    (Or.inr (hii_of H ht h1 hq))

/-- `WallMNT` in the shape of `WallMN` (the two guards are ignored). -/
theorem wallMN_of_T (N : NF29 x) (hM : WallMNT N) : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
    -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 → N.h2 ≤ -N.a2 → N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) →
          (1 + -N.a2 - N.h2) * (N.b0 - 1) + -N.b2 * (-N.a0 - N.h0) < 0 :=
  fun hs hq hJ _ hck h4 hu => hM hs hq hJ hck h4 hu

end Minimality.H29.WallM
