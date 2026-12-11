module

public import Minimality.EdgeTiltBD
public import Minimality.Type24Side

@[expose] public section

set_option autoImplicit false

/-!
# HT137: Tail Closed by EV-Tilt (`T36`, `T32`) + EV-Tilt / Rim View with a Middle

## Part 1: Tail Instances (`T36`, `T32`)
On the type-24 facet structure `T24.SAT.s0x_S24` with rim `cLink3 := ![0, 4, 6, 2, 5]` (link of
vertex `3`), `ULink3 := {1, 2, 4, 5}` (facet `0 = {0, 1, 2}` is not needed for `S0xCycUD`), and
`DLink3 := {3, 6, 7, 8}`:
1. `isRupert_tail_T36`: `p = 3, J = 6` (`u₀ = x 6 - x 3`), `F₁ = 7, F₂ = 8`, `v₁ = 4, v₂ = 2`,
   pair `(1, 3)` (`z4, z0, z5 < z2 < z6`), needing only `0 < ⟪F.N 2, x 6 - x 3⟫`.
2. `isRupert_tail_T32`: `p = 3, J = 2` (`u₀ = x 2 - x 3`), `F₁ = 6, F₂ = 7`, `v₁ = 6, v₂ = 0`,
   pair `(3, 2)` (`z5, z0, z4 < z6 < z2`), needing only `0 < ⟪F.N 1, x 2 - x 3⟫` and
   `0 < ⟪F.N 4, x 2 - x 3⟫`.

## Part 2: EV-Tilt / Rim View with a Middle (`EdgeMiddle`, no `NoHDNRim`)
1. `isRupert_of_edgeChords_depthSeparated_torque`: Theorem 8.9 with `M` (`EdgeMiddle`) and
   `pairTorque ≠ 0` + `PairInterior` in place of `¬ HasHorizontalDoubleNormal`.
2. `isRupert_of_edgeView_depthSeparated_rim_torque`: Theorem 8.10 at a view `u` with `M`
   (`EdgeMiddle`), `DepthSepAt`, and `⟪Wv (p (a + 1) - p a) (p c - p a), u⟫ ≠ 0` in place of
   `NoHDNRim`.
-/

namespace Minimality.TailEVT

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt

/-! ### Part 1: `T36` and `T32` -/

/-- Rim `0 4 6 2 5`: the link of vertex `3` of type 24. -/
def cLink3 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]

/-- Up facets for the link of vertex `3` (facet `0 = {0, 1, 2}` is omitted). -/
def ULink3 : Finset (Fin 9) := {1, 2, 4, 5}

/-- Down facets for the link of vertex `3` (the four facets containing `3`). -/
def DLink3 : Finset (Fin 9) := {3, 6, 7, 8}

theorem cyc_cLink3 : S0xCycUD T24.SAT.s0x_S24 cLink3 ULink3 DLink3 := by decide
theorem inj_cLink3 : Function.Injective cLink3 := by decide

private lemma up_of_mem_not_mem {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    {p J : Fin 7} (t : Fin 9) (hJ : J ∈ T24.SAT.s0x_S24 t) (hp : p ∉ T24.SAT.s0x_S24 t) :
    0 < ⟪F.N t, x J - x p⟫ := by
  rw [F.inner_sub, F.zero t J hJ, zero_sub, neg_pos]
  exact F.neg t p hp

private lemma dn_of_mem_not_mem {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    {p J : Fin 7} (t : Fin 9) (hp : p ∈ T24.SAT.s0x_S24 t) (hJ : J ∉ T24.SAT.s0x_S24 t) :
    ⟪F.N t, x J - x p⟫ < 0 := by
  rw [F.inner_sub, F.zero t p hp, sub_zero]
  exact F.neg t J hJ

/-- **`T36`**: `p = 3`, `J = 6` (`u₀ = x 6 - x 3`), `F₁ = 7`, `F₂ = 8`, `v₁ = 4`, `v₂ = 2`,
pair `(1, 3)` (`z4, z0, z5 < z2 < z6`), needing only `hC : 0 < ⟪F.N 2, x 6 - x 3⟫`. -/
theorem isRupert_tail_T36 {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (hC : 0 < ⟪F.N 2, x 6 - x 3⟫)
    (hpp : ParPairAt (fun i => x (cLink3 i)) (x 6 - x 3) 1 3)
    (hz4 : ⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫)
    (hz0 : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫)
    (hz5 : ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫)
    (hz6 : ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) :
    IsRupert (univ.image x) := by
  have hz : DepthSepZ (fun i => ⟪x (cLink3 i), x 6 - x 3⟫) 1 3 := by
    right
    have hval : ((1 - 3 : ZMod 5).val) = 3 := by decide
    rw [hval]
    refine ⟨fun s hs0 hs3 => ?_, fun s hs3 hs5 => ?_⟩
    · interval_cases s <;> push_cast
      · simpa only [show cLink3 (3 + 1) = 5 by decide, show cLink3 3 = 2 by decide] using hz5
      · simpa only [show cLink3 (3 + 2) = 0 by decide, show cLink3 3 = 2 by decide] using hz0
      · simpa only [show cLink3 (3 + 3) = 4 by decide, show cLink3 3 = 2 by decide] using hz4
    · interval_cases s <;> push_cast
      · simpa only [show cLink3 (3 + 4) = 6 by decide, show cLink3 3 = 2 by decide] using hz6
  refine isRupert_edgeView_link_torque F (EdgeViewLink.inj_of_fac24 F) (by norm_num)
    inj_cLink3 cyc_cLink3 (F₁ := 7) (F₂ := 8) (p := 3) (J := 6) (v₁ := 4) (v₂ := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun t ht => ?_) (fun t ht h7 h8 => ?_) hpp hz
  · simp only [ULink3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact up_of_mem_not_mem F 1 (by decide) (by decide)
    · exact hC
    · exact up_of_mem_not_mem F 4 (by decide) (by decide)
    · exact up_of_mem_not_mem F 5 (by decide) (by decide)
  · simp only [DLink3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact dn_of_mem_not_mem F 3 (by decide) (by decide)
    · exact dn_of_mem_not_mem F 6 (by decide) (by decide)
    · exact absurd rfl h7
    · exact absurd rfl h8

/-- **`T32`**: `p = 3`, `J = 2` (`u₀ = x 2 - x 3`), `F₁ = 6`, `F₂ = 7`, `v₁ = 6`, `v₂ = 0`,
pair `(3, 2)` (`z5, z0, z4 < z6 < z2`), needing only `hB : 0 < ⟪F.N 1, x 2 - x 3⟫` and
`hE : 0 < ⟪F.N 4, x 2 - x 3⟫`. -/
theorem isRupert_tail_T32 {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (hB : 0 < ⟪F.N 1, x 2 - x 3⟫)
    (hE : 0 < ⟪F.N 4, x 2 - x 3⟫)
    (hpp : ParPairAt (fun i => x (cLink3 i)) (x 2 - x 3) 3 2)
    (hz2 : ⟪x 6, x 2 - x 3⟫ < ⟪x 2, x 2 - x 3⟫)
    (hz5 : ⟪x 5, x 2 - x 3⟫ < ⟪x 6, x 2 - x 3⟫)
    (hz0 : ⟪x 0, x 2 - x 3⟫ < ⟪x 6, x 2 - x 3⟫)
    (hz4 : ⟪x 4, x 2 - x 3⟫ < ⟪x 6, x 2 - x 3⟫) :
    IsRupert (univ.image x) := by
  have hz : DepthSepZ (fun i => ⟪x (cLink3 i), x 2 - x 3⟫) 3 2 := by
    left
    have hval : ((3 - 2 : ZMod 5).val) = 1 := by decide
    rw [hval]
    refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs5 => ?_⟩
    · interval_cases s <;> push_cast
      · simpa only [show cLink3 (2 + 1) = 2 by decide, show cLink3 2 = 6 by decide] using hz2
    · interval_cases s <;> push_cast
      · simpa only [show cLink3 (2 + 2) = 5 by decide, show cLink3 2 = 6 by decide] using hz5
      · simpa only [show cLink3 (2 + 3) = 0 by decide, show cLink3 2 = 6 by decide] using hz0
      · simpa only [show cLink3 (2 + 4) = 4 by decide, show cLink3 2 = 6 by decide] using hz4
  refine isRupert_edgeView_link_torque F (EdgeViewLink.inj_of_fac24 F) (by norm_num)
    inj_cLink3 cyc_cLink3 (F₁ := 6) (F₂ := 7) (p := 3) (J := 2) (v₁ := 6) (v₂ := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun t ht => ?_) (fun t ht h6 h7 => ?_) hpp hz
  · simp only [ULink3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hB
    · exact up_of_mem_not_mem F 2 (by decide) (by decide)
    · exact hE
    · exact up_of_mem_not_mem F 5 (by decide) (by decide)
  · simp only [DLink3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact dn_of_mem_not_mem F 3 (by decide) (by decide)
    · exact absurd rfl h6
    · exact absurd rfl h7
    · exact dn_of_mem_not_mem F 8 (by decide) (by decide)

/-- Rim `0 1 2 3 4`: valid `S0xCycUD` rim for edge `p = 6, J = 3` (`u₀ = x 3 - x 6`). -/
def c63 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

/-- Up facets for `c63`: `{0, 3, 6}` (facets `3` and `6` face up automatically at `x 3 - x 6`). -/
def U63 : Finset (Fin 9) := {0, 3, 6}

/-- Down facets for `c63`: `{1, 4, 5, 7, 8}` (`7, 8` are `F₁, F₂`; `1, 4, 5` face down automatically). -/
def Dn63 : Finset (Fin 9) := {1, 4, 5, 7, 8}

theorem cyc_c63 : S0xCycUD T24.SAT.s0x_S24 c63 U63 Dn63 := by decide
theorem inj_c63 : Function.Injective c63 := by decide

/-- **`T63`**: `p = 6`, `J = 3` (`u₀ = x 3 - x 6`), `F₁ = 7`, `F₂ = 8`, `v₁ = 4`, `v₂ = 2`,
rim `c63 = ![0, 1, 2, 3, 4]`, pair `(3, 2)` (`z4, z0, z1 < z2 < z3`), needing only
`hA : 0 < ⟪F.N 0, x 3 - x 6⟫`. -/
theorem isRupert_tail_T63 {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (hA : 0 < ⟪F.N 0, x 3 - x 6⟫)
    (hpp : ParPairAt (fun i => x (c63 i)) (x 3 - x 6) 3 2)
    (hz3 : ⟪x 2, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫)
    (hz4 : ⟪x 4, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫)
    (hz0 : ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫)
    (hz1 : ⟪x 1, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫) :
    IsRupert (univ.image x) := by
  have hz : DepthSepZ (fun i => ⟪x (c63 i), x 3 - x 6⟫) 3 2 := by
    left
    have hval : ((3 - 2 : ZMod 5).val) = 1 := by decide
    rw [hval]
    refine ⟨fun s hs0 hs1 => ?_, fun s hs1 hs5 => ?_⟩
    · interval_cases s <;> push_cast
      · simpa only [show c63 (2 + 1) = 3 by decide, show c63 2 = 2 by decide] using hz3
    · interval_cases s <;> push_cast
      · simpa only [show c63 (2 + 2) = 4 by decide, show c63 2 = 2 by decide] using hz4
      · simpa only [show c63 (2 + 3) = 0 by decide, show c63 2 = 2 by decide] using hz0
      · simpa only [show c63 (2 + 4) = 1 by decide, show c63 2 = 2 by decide] using hz1
  refine isRupert_edgeView_link_torque F (EdgeViewLink.inj_of_fac24 F) (by norm_num)
    inj_c63 cyc_c63 (F₁ := 7) (F₂ := 8) (p := 6) (J := 3) (v₁ := 4) (v₂ := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun t ht => ?_) (fun t ht h7 h8 => ?_) hpp hz
  · simp only [U63, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact hA
    · exact up_of_mem_not_mem F 3 (by decide) (by decide)
    · exact up_of_mem_not_mem F 6 (by decide) (by decide)
  · simp only [Dn63, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact dn_of_mem_not_mem F 1 (by decide) (by decide)
    · exact dn_of_mem_not_mem F 4 (by decide) (by decide)
    · exact dn_of_mem_not_mem F 5 (by decide) (by decide)
    · exact absurd rfl h7
    · exact absurd rfl h8

/-- **`T32` tilt form**: same data as `isRupert_tail_T32`, using `isRupert_edgeView_link_torque_tilt`
with `DepthSepZ` holding eventually along `x 2 - x 3 + ε • (l • (x 6 - x 3) + (x 0 - x 3))` (`0 < l`)
and `hW` nonzero on `u₀` or the tilt. -/
theorem isRupert_tail_T32_tilt {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (hB : 0 < ⟪F.N 1, x 2 - x 3⟫)
    (hE : 0 < ⟪F.N 4, x 2 - x 3⟫)
    {l : ℝ} (hl : 0 < l)
    (hpp : ParPairAt (fun i => x (cLink3 i)) (x 2 - x 3) 3 2)
    (hz : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      DepthSepZ (fun i => ⟪x (cLink3 i), x 2 - x 3 + ε • (l • (x 6 - x 3) + (x 0 - x 3))⟫) 3 2)
    (hW : ⟪Wv (x (cLink3 (3 + 1)) - x (cLink3 3)) (x (cLink3 2) - x (cLink3 3)), x 2 - x 3⟫ ≠ 0 ∨
      ⟪Wv (x (cLink3 (3 + 1)) - x (cLink3 3)) (x (cLink3 2) - x (cLink3 3)),
        l • (x 6 - x 3) + (x 0 - x 3)⟫ ≠ 0) :
    IsRupert (univ.image x) := by
  have hpp_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ParPairAt (fun i => x (cLink3 i)) (x 2 - x 3 + ε • (l • (x 6 - x 3) + (x 0 - x 3))) 3 2 :=
    FaceCircle.ev_parPairAt _ hpp
  have hds : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      DepthSepAt (fun i => x (cLink3 i)) (x 2 - x 3 + ε • (l • (x 6 - x 3) + (x 0 - x 3))) 3 2 :=
    hpp_ev.and hz |>.mono fun _ ⟨h1, h2⟩ => depthSepAt_of h1 h2
  refine isRupert_edgeView_link_torque_tilt F (EdgeViewLink.inj_of_fac24 F) (by norm_num)
    inj_cLink3 cyc_cLink3 (F₁ := 6) (F₂ := 7) (p := 3) (J := 2) (v₁ := 6) (v₂ := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hl
    (fun t ht => ?_) (fun t ht h6 h7 => ?_) hds hW
  · simp only [ULink3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl hB
    · exact Or.inl (up_of_mem_not_mem F 2 (by decide) (by decide))
    · exact Or.inl hE
    · exact Or.inl (up_of_mem_not_mem F 5 (by decide) (by decide))
  · simp only [DLink3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (dn_of_mem_not_mem F 3 (by decide) (by decide))
    · exact absurd rfl h6
    · exact absurd rfl h7
    · exact Or.inl (dn_of_mem_not_mem F 8 (by decide) (by decide))

/-! ### Part 2: EV-Tilt / Rim View with a Middle (`EdgeMiddle`, no `NoHDNRim`) -/

/-- **Theorem 8.9 with a depth-separated `K_v` and the torque hypothesis** (no
`¬ HasHorizontalDoubleNormal`): `exists_firstOrderInward_image_of_depthSeparated_torque`
plugged into `isRupert_of_edgeChords_of_firstOrderInward`. -/
theorem isRupert_of_edgeChords_depthSeparated_torque (V M : Finset ℝ³)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R ∈ SO3) {u₀ : ℝ³} {r : ℝ} (hr : 0 < r)
    (hRu : R.toEuclideanLin u₀ = r • ez) {k : ℕ} [NeZero k] (x : ZMod k → ℝ³)
    (i₀ : ZMod k) (w : ℝ³) (h : ℝ) (hwV : w ∈ V) (hw : w = x i₀ - h • u₀) (hh : h ≠ 0)
    (hxV : ∀ i, x i ∈ V) (hxM : ∀ i, x i ∉ M)
    (hp : IsCcwPolygon (fun i => proj_xy (R.toEuclideanLin (x i))))
    (hin : ∀ v ∈ V, v ∉ M → v ≠ w → (∀ i, v ≠ x i) → proj_xy (R.toEuclideanLin v) ∈
      interior (convexHull ℝ (Set.range fun i => proj_xy (R.toEuclideanLin (x i)))))
    {a c : ZMod k}
    (hds : IsDepthSeparatedPair (fun i => proj_xy (R.toEuclideanLin (x i)))
      (fun i => (R.toEuclideanLin (x i)) 2) a c)
    (hint : PairInterior (fun i => proj_xy (R.toEuclideanLin (x i))) a c)
    (hτ : pairTorque (fun i => proj_xy (R.toEuclideanLin (x i)))
      (fun i => (R.toEuclideanLin (x i)) 2) a c ≠ 0)
    (hM : ∀ m ∈ M, EdgeMiddle u₀ (x i₀) w (x (i₀ + 1)) (x (i₀ - 1)) h m) :
    IsRupert V := by
  classical
  exact isRupert_of_edgeChords_of_firstOrderInward V M R hR hr hRu x i₀ w h hwV hw hh hxV hxM hp
    hin (exists_firstOrderInward_image_of_depthSeparated_torque ((V \ M).erase w) R x
      (fun i => mem_erase.mpr ⟨corner_ne_axle hr hRu hp hw hh i, mem_sdiff.mpr ⟨hxV i, hxM i⟩⟩)
      hp
      (fun v hv hvx => by
        obtain ⟨hvw, hv'⟩ := mem_erase.mp hv
        exact hin v (mem_sdiff.mp hv').1 (mem_sdiff.mp hv').2 hvw hvx)
      hds hint hτ) hM

/-- **Theorem 8.10 at an edge view with a middle, torque form** (no `NoHDNRim`):
middles `M` (`EdgeMiddle`) are excluded from the rim `p` and from `DepthSepAt`, and
`NoHDNRim` is replaced by `⟪Wv (p (a + 1) - p a) (p c - p a), u⟫ ≠ 0`. -/
theorem isRupert_of_edgeView_depthSeparated_rim_torque (V M : Finset ℝ³) (u : ℝ³) (hu : u ≠ 0)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (p : ZMod k → ℝ³) (i₀ : ZMod k) (w : ℝ³) (h : ℝ)
    (hwV : w ∈ V) (hw : w = p i₀ - h • u) (hh : h ≠ 0) (hpV : ∀ i, p i ∈ V) (hpM : ∀ i, p i ∉ M)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (p (i + 1) - p i) (p j - p i) u)
    (hrest : ∀ v ∈ V, v ∉ M → v ≠ w → (∀ j, v ≠ p j) → ∀ i,
      0 < det3 (p (i + 1) - p i) (v - p i) u)
    {a c : ZMod k} (hds : DepthSepAt p u a c)
    (hW : ⟪Wv (p (a + 1) - p a) (p c - p a), u⟫ ≠ 0)
    (hM : ∀ m ∈ M, EdgeMiddle u (p i₀) w (p (i₀ + 1)) (p (i₀ - 1)) h m) :
    IsRupert V := by
  classical
  obtain ⟨R, hR, ρ, hρ, hRu⟩ := exists_rotation_to_ez_pos u hu
  have hp : IsCcwPolygon (fun i => proj_xy (R.toEuclideanLin (p i))) := by
    refine ⟨hk, fun i j hi hj => ?_⟩
    simp only [proj_rot_sub]
    exact cross2_proj_rot_pos hR hρ hRu (hcyc i j hi hj)
  have hdepth := depth_rot hR hρ.ne' hRu
  have hds' := isDepthSeparatedPair_of_depthSepAt hR hρ hRu p hk hcyc hds
  have hint := pairInterior_of_depthSepAt hR hρ hRu p hk hcyc hds
  have hden : ⟪p (a + 1) - p a, u⟫ ≠ 0 := by
    intro h0
    have hz := hint.depth_between hds'
    simp only [hdepth] at hz
    rw [inner_sub_left] at h0
    have e : ⟪p (a + 1), u⟫ = ⟪p a, u⟫ := by linarith
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [e] at h2 <;> linarith
  have hτ : pairTorque (fun i => proj_xy (R.toEuclideanLin (p i)))
      (fun i => (R.toEuclideanLin (p i)) 2) a c ≠ 0 := by
    rw [pairTorque_rot_eq hR hρ hRu p a c hden]
    intro h0
    apply hW
    rw [← torque3_mul_inner p u a c hden, h0, zero_mul]
  refine isRupert_of_edgeChords_depthSeparated_torque V M R hR hρ hRu p i₀ w h hwV hw hh hpV hpM
    hp (fun v hv hvM hvw hvp => ?_) hds' hint hτ hM
  refine hp.mem_interior_of_left fun i => ?_
  simp only [proj_rot_sub]
  exact cross2_proj_rot_pos hR hρ hRu (hrest v hv hvM hvw hvp i)

end Minimality.TailEVT

#print axioms Minimality.TailEVT.cyc_cLink3
#print axioms Minimality.TailEVT.isRupert_tail_T36
#print axioms Minimality.TailEVT.isRupert_tail_T32
#print axioms Minimality.TailEVT.isRupert_of_edgeChords_depthSeparated_torque
#print axioms Minimality.TailEVT.isRupert_of_edgeView_depthSeparated_rim_torque
#print axioms Minimality.TailEVT.cyc_c63
#print axioms Minimality.TailEVT.isRupert_tail_T63
#print axioms Minimality.TailEVT.isRupert_tail_T32_tilt
