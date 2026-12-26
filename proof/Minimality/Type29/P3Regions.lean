module

public import Minimality.Type29.WallHKClose
public import Minimality.Type29.PlanarRegion
public import Minimality.Type29.FarRegion
public import Minimality.Type29.WallM
public import Minimality.Type29.OrdStrict
public import Minimality.Type29.EndgameTie

/-!
# Type 29, P3 replay: the far and planar regions and wall M without the tie guard `t c ≠ s e`

Copies of `FarRegion.belowF`, `PlanarRegion.belowP` with the field `hne` deleted from the regions
(neither below-theorem uses it); the final endgame call becomes `EndgameTie.endgame'`.
`WallM.wallMT_of`: `m1 > 0` on the main side with no tie and no `m1` guard (including the case `m1 ≤ 0`).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts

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

/-- `RegionFarT` is the part `m1 > 0` of `RegionFar0T`. -/
private theorem RegionFarT.toF0T {a b h c e k s t : ℝ} (R : RegionFarT a b h c e k s t) : RegionFar0T a b h c e k s t :=
  { R.toGuardT with hL := R.hL, hm := R.hm.le, hq := R.hq, h1 := R.h1, hx := R.hx, hμ := R.hμ }

end scalar

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

private theorem farT_false (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionFarT a b h c e k s t) : False :=
  EndgameTie.endgame' N hN hOB ha2 hb0 L H (add_pos (mul_pos H.ht H.x0F4) (mul_pos (sub_pos.2 R.hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he))))
    R.ht1 R.hg R.hhk R.hL (belowFT N hN hOB ha2 hb0 L H R.toF0T) (Or.inr (F0_pos H R.ht1 R.h1 R.hhk R.hq))

/-- `RegionFarT` in the letters of the normal form. -/
def RegionFarNT (N : NF29 x) : Prop := RegionFarT (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionFarT_false (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) : ¬ RegionFarNT N :=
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
  hq : a * (1 - k) - c * (1 - h) ≤ 0
  h1 : h ≤ 1
  hka : 0 < h * (1 + e) - k * (1 - b)
  pos : ∀ ν v : ℝ, 0 ≤ ν → a * ν < b → s * ν + t ≤ v → (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
    c * ((1 - b - h * v + a * ν) * (b - a * ν)) < a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v))
  neg : ∀ ν v : ℝ, ν ≤ 0 → s * ν + t ≤ v → (1 + c - k) * h * v ≤ (1 + c - k) * a * ν + e * (a - h) →
    c * ((1 - b - h * v + a * ν) * (b - a * ν)) + a * (h * c + a * (1 - k)) * (ν * (e + c * ν - k * v)) <
      a * ((k * b + h * e - (k * a - h * c) * ν) * (e + c * ν + (1 - k) * v))

/-- `RegionPlanarT` is the part `m1 > 0` of `RegionPlanar0T`. -/
private theorem RegionPlanarT.toP0T {a b h c e k s t : ℝ} (R : RegionPlanarT a b h c e k s t) : RegionPlanar0T a b h c e k s t :=
  { R.toGuardT with hL := R.hL, hm := R.hm.le, hq := R.hq, h1 := R.h1, hka := R.hka, pos := R.pos, neg := R.neg }

end scalar

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- **No Nopert in the region `RegionPlanar`.** -/

private theorem planarT_false (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionPlanarT a b h c e k s t) : False :=
  EndgameTie.endgame' N hN hOB ha2 hb0 L H (add_pos (mul_pos H.ht H.x0F4) (mul_pos (sub_pos.2 R.hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he))))
    R.ht1 R.hg R.hhk R.hL (belowPT N hN hOB ha2 hb0 L H R.toP0T) (Or.inr (F0_pos H R.ht1 R.h1 R.hhk R.hq))

/-- `RegionPlanarT` in the letters of the normal form. -/
def RegionPlanarNT (N : NF29 x) : Prop := RegionPlanarT (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionPlanarT_false (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) : ¬ RegionPlanarNT N :=
  fun R => planarT_false N hN hOB ha2 hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N ha2 hb0) R

end geom

end Minimality.H29.PlanarRegion

namespace Minimality.H29.WallM
open Minimality.H29.Edge34 Minimality.H29.Transport Minimality.H29.WallOrd

variable {x : Fin 7 → ℝ³}

/-- **Wall M without guards**: `m1 > 0` on the main side given `k ≤ c`, `h (1 + c) ≤ k a`, `u ≥ 0`
(no tie `t c ≠ s e`, no `m1 ≠ 0`; the case `m1 ≤ 0` goes via `EndgameTie.endgame'`). -/
def WallMNT (N : NF29 x) : Prop :=
  1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    N.h2 ≤ -N.a2 → N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) →
          (1 + -N.a2 - N.h2) * (N.b0 - 1) + -N.b2 * (-N.a0 - N.h0) < 0

theorem wallMT_of (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N) (hOS : OrdStrict.WallOrdSN N) : WallMNT N := by
  intro hs hq hJ hck h4 hu
  by_contra hm
  push Not at hm
  have H := cvx_of N hD.ha2 hD.hb0
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := WallHKClose.hk_lt N hN hD hq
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
    (Or.inr (F0_pos H ht h1 hhk hq))

/-- `WallMNT` in the shape of `WallMN` (the two guards are ignored). -/
theorem wallMN_of_T (N : NF29 x) (hM : WallMNT N) : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) ≤ 0 →
    -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
    (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 → N.h2 ≤ -N.a2 → N.h0 * (1 + -N.a2) ≤ N.h2 * -N.a0 →
      0 ≤ (1 - N.t) * (-N.a0 * (1 + -N.a2 - N.h2)) + N.s * (-N.b2 * (-N.a0 - N.h0) - N.h0 * (1 + -N.a2 - N.h2)) →
          (1 + -N.a2 - N.h2) * (N.b0 - 1) + -N.b2 * (-N.a0 - N.h0) < 0 :=
  fun hs hq hJ _ hck h4 hu => hM hs hq hJ hck h4 hu

end Minimality.H29.WallM
