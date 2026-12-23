module

public import Minimality.Type29.WallH4U

/-!
# Type 29: the region Planar at `m = 1` for `k ≥ 1`

`PlanarRegion.planar0_false` closes `RegionPlanar0` (Planar with `m1 ≥ 0`; the case `m1 = 0` by Hydrogen's `TieM1Wire`
lemmas, HT480d).  At `m1 = 0` and `k ≥ 1` the two quantified fields `pos` and `neg` hold outright (`TieM1.pos_of_kge1`,
`TieM1.neg_of_kge1`, Hydrogen HT480c), so the region needs only scalar fields.
-/

@[expose] public section

noncomputable section

open Finset
open Finset
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.TieKC Minimality.H29.WallOrd Minimality.H29.WallM Minimality.H29.WallH4 Minimality.H29.WallU Minimality.H29.WallFar Minimality.H29.WallCK Minimality.H29.TieHK Minimality.H29.Coverage2 Minimality.H29.PlanarS
open Minimality.H29.WallE01 Minimality.H29.TieD1 Minimality.H29.OrdStrict Minimality.H29.Tie356 Minimality.H29.PlanarS Minimality.H29.Consolidate Minimality.H29.WallH4U Minimality.H29.PlanarRegion

namespace Minimality.H29.WallM1

section scalar
variable {a b h c e k s t : ℝ}

/-- **Planar at `m = 1`, `k ≥ 1`**: the scalar fields of `RegionPlanar0` at `m1 = 0`, with `1 ≤ k`, `h s < a` and `K ≤ h s`. -/
structure RegionPlanarM1 (a b h c e k s t : ℝ) : Prop extends Transport.GuardT a b h c e k s t where
  hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hm1 : (1 + c - k) * (1 - b) = e * (a - h)
  hq : a * (1 - k) - c * (1 - h) < 0
  h1 : h ≤ 1
  hne : t * c ≠ s * e
  hka : 0 < h * (1 + e) - k * (1 - b)
  hk1 : 1 ≤ k
  hhs : h * s < a
  hKs : k * a - h * c ≤ h * s

theorem RegionPlanarM1.toP0 (R : RegionPlanarM1 a b h c e k s t) (H : Cvx a b h c e k s t) : RegionPlanar0 a b h c e k s t where
  toGuardT := R.toGuardT
  hL := R.hL
  hm := by linarith [R.hm1]
  hq := R.hq
  h1 := R.h1
  hne := R.hne
  hka := R.hka
  pos := fun ν v h0 hb hUY hYT => by
    have := TieM1.pos_of_kge1 (ν := ν) (v := v) H.ha H.hb H.hh H.he R.hk1 R.hck R.hal H.hs R.hhs R.hKs H.ht
      (by linarith [H.x2F7]) R.hm1 h0 hb hUY hYT
    unfold TieM1.Fmar at this; linarith
  neg := fun ν v h0 hUY hYT => by
    have := TieM1.neg_of_kge1 (ν := ν) (v := v) H.ha H.hb H.hh H.he R.hk1 R.hck R.hal R.hm1 R.hhs H.ht
      (by linarith [H.x2F7]) h0 hUY hYT
    unfold TieM1.Gmar TieM1.Fmar at this; linarith

end scalar

section wall
variable {x : Fin 7 → ℝ³}

/-- `RegionPlanarM1` in the letters of the normal form. -/
def RegionPlanarM1N (N : NF29 x) : Prop := RegionPlanarM1 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionPlanarM1_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) :
    ¬ RegionPlanarM1N N := fun R =>
  planar0_false N hN hOB ha2 hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N ha2 hb0) (R.toP0 (cvx_of N ha2 hb0))

end wall

end Minimality.H29.WallM1
