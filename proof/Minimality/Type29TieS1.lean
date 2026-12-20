module

public import Minimality.Type29ChamberHA

/-!
# Type 29: the tie `s = 1`, `q > 0`

At `s = 1` the facet 346 contains the direction of the edge 15, and `x4 - x6 = t (x1 - x5)`.  Look along this edge, with a tilt.
* `h < a`: the tilt gives the rim 0143, whose row `3, 4` at the view `B = x4 - x6` is `0 ≤ ⟪U - B, B⟫ = ⟪U, B⟫ - ⟪B, B⟫ < 0`.
* `a ≤ h`: the other tilt gives the rim 01463 (as in `EdgeTie.e03a_s_one`).  With `z` the depth, `z3 ≤ z6 < z4`, and `x0 - x1 = h (x3 - x4) - b (x1 - x5) + (a - h)(x1 - x4)`.
  If the rim fails, then `z1 ≤ z0`, `z3 ≤ z0`, `z1 ≤ z4`, against `(1 - h)(z0 - z1) + a (z4 - z1) + b |x1 - x5|² + h (z0 - z3) = 0`; or `z3 = z6`, that is `⟪U, B⟫ = 0`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.TieS1
open Minimality.H29.Edge34 Minimality.EdgeTie Minimality.SVC Minimality.SVCC Minimality.LexCell

section geom
variable {x : Fin 7 → ℝ³}

/-- The case `h < a`: the row `3, 4` of the rim 0143 along the edge 15. -/
theorem s1_false_of_lt (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x) (hs : N.s = 1)
    (h1 : N.h0 ≤ 1) (hg : N.a2 + N.h2 ≤ 1) (hq : 0 < g5 N) (hL : N.h0 < -N.a0) : False := by
  have H := cvx_of N ha2 hb0
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hgl : 0 < 1 + -N.a2 - N.h2 := by
    refine lt_of_le_of_ne (by linarith) fun h => ?_
    unfold g5 at hq
    rw [show 1 - N.h2 = N.a2 by linarith] at hq
    nlinarith [mul_nonneg (neg_pos.2 ha2).le (sub_nonneg.2 h1), mul_pos (neg_pos.2 N.ha0) (neg_pos.2 ha2)]
  have hq' : 0 < -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) := by unfold g5 at hq; linarith
  have h46 : x 4 - x 6 = Y N 0 N.t 0 := by
    have h6 : x 6 - x 1 = N.s • (x 4 - x 1) + N.t • (x 5 - x 1) := by nf29_vec N
    rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, h6, hs]; unfold Y; module
  have r : 0 ≤ ⟪x 3 - x 4, Y N 0 N.t 0⟫ := by
    generalize -N.a0 = a, N.b0 = b, N.h0 = h, -N.a2 = c, -N.b2 = e, N.h2 = k, N.s = s, N.t = t at L H hs hL hgl hq' ⊢
    subst hs
    have ht := H.ht
    have i1 := mul_pos (add_pos H.ha H.hh) (sub_pos.2 hL)
    have i2 := mul_pos H.ha (sub_pos.2 hL)
    have i3 := mul_pos ht (sub_pos.2 hL)
    have i4 := mul_pos H.x0F4 ht
    have i5 := mul_pos hq' ht
    have i6 := mul_pos H.ha ht
    have i7 := mul_pos H.hk ht
    have i8 := mul_pos hgl ht
    refine row_gen N hN ha2 hb0 L 0 (v := ![0, t, 0]) (d := ![2 * a, 0, -(a + h)]) (fun i => ?_) 3
    fin_cases i
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · simp [rimSgn, ffp]
      · simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · simp [rimSgn, ffp]
      · simp [rimSgn, ffp]; linarith [H.ha, H.hh]
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · simp [rimSgn, ffp]
      · simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
  rw [← h46, show x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) by abel, inner_sub_left] at r
  have hB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  linarith [hOB.1]

/-- The case `a ≤ h`: the rim 01463 along the edge 15, off `⟪U, B⟫ = 0`. -/
theorem s1_lex_of_ge (N : NF29 x) (hb0 : 0 < N.b0) (hs : N.s = 1) (h1 : N.h0 ≤ 1) (hg : 0 < g5 N) (hL : -N.a0 ≤ N.h0)
    (hUB : ⟪x 3 - x 6, x 4 - x 6⟫ < 0) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  have hD := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  have z1 : ⟪F.N 1, x 1 - x 5⟫ = 0 := edge_zero F 1 (by decide) (by decide)
  have z5 : ⟪F.N 5, x 1 - x 5⟫ = 0 := edge_zero F 5 (by decide) (by decide)
  have z7 : ⟪F.N 7, x 1 - x 5⟫ = 0 := by rw [hF, facing_eq, slk15_7, hs]; ring
  have p2 : 0 < ⟪F.N 2, x 1 - x 5⟫ := by rw [hF, facing_eq, slk15_2]; exact mul_pos hD hg
  obtain ⟨ε, hε, he⟩ : ∃ ε : ℝ, 0 < ε ∧ 0 < 1 - ε * (-N.a0 - N.h0) := by
    refine ⟨1 / (|-N.a0 - N.h0| + 1), by positivity, ?_⟩
    have h1 : 0 < |-N.a0 - N.h0| + 1 := by positivity
    rw [sub_pos, div_mul_eq_mul_div, one_mul, div_lt_one h1]
    linarith [le_abs_self (-N.a0 - N.h0)]
  have e1 : ⟪F.N 1, (x 4 - x 1) + ε • (x 0 - x 1)⟫ < 0 := by
    rw [inner_add_right, real_inner_smul_right, edge_zero F 1 (i := 0) (j := 1) (by decide) (by decide)]
    linarith [edge_neg F 1 (i := 4) (j := 1) (by decide) (by decide)]
  have e5 : ⟪F.N 5, (x 4 - x 1) + ε • (x 0 - x 1)⟫ < 0 := by
    rw [inner_add_right, real_inner_smul_right, edge_zero F 5 (i := 4) (j := 1) (by decide) (by decide)]
    nlinarith [edge_neg F 5 (i := 0) (j := 1) (by decide) (by decide)]
  have e7 : 0 < ⟪F.N 7, (x 4 - x 1) + ε • (x 0 - x 1)⟫ := by
    rw [inner_add_right, real_inner_smul_right, hF, facing_eq, facing_eq, slk_346, slk_346, slk_346]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, hs]
    have := mul_pos hD (mul_pos N.ht he)
    linarith
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![0, 1, 4, 6, 3] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![0, 1, 4, 6, 3] : Fin 5 → Fin 7) := by decide
        exact h) (U := {0, 2, 4, 7}) (Dn := {1, 3, 5, 8})
    (by unfold S0xCycUD; decide) (x 1 - x 5) ((x 4 - x 1) + ε • (x 0 - x 1)) 0
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl (edge_pos F _ (by decide) (by decide))
        | exact Or.inl p2
        | exact Or.inr ⟨z7, Or.inl e7⟩)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl (neg_pos.2 (edge_neg F _ (by decide) (by decide)))
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z1, Or.inl (neg_pos.2 e1)⟩
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z5, Or.inl (neg_pos.2 e5)⟩)
  have r6 : x 4 - x 6 = N.t • (x 1 - x 5) := by
    rw [N.x6, N.x1, N.x4, N.x5, hs]; simp only [nfP]; module
  have hp : 0 < ⟪x 1 - x 5, x 1 - x 5⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have k46 : ⟪x 6, x 1 - x 5⟫ < ⟪x 4, x 1 - x 5⟫ := by
    have h := mul_pos N.ht hp
    rw [← real_inner_smul_left, ← r6, inner_sub_left] at h
    linarith
  have k36 : ⟪x 3, x 1 - x 5⟫ < ⟪x 6, x 1 - x 5⟫ := by
    rw [r6, real_inner_smul_right] at hUB
    have h := neg_of_mul_neg_right hUB N.ht.le
    rw [inner_sub_left] at h
    linarith
  have r0 : x 0 - x 1 = N.h0 • (x 3 - x 4) - N.b0 • (x 1 - x 5) + (-N.a0 - N.h0) • (x 1 - x 4) := by
    rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have z0 : ⟪x 0, x 1 - x 5⟫ - ⟪x 1, x 1 - x 5⟫ = N.h0 * (⟪x 3, x 1 - x 5⟫ - ⟪x 4, x 1 - x 5⟫) - N.b0 * ⟪x 1 - x 5, x 1 - x 5⟫ +
      (-N.a0 - N.h0) * (⟪x 1, x 1 - x 5⟫ - ⟪x 4, x 1 - x 5⟫) := by
    have h := congrArg (fun y => ⟪y, x 1 - x 5⟫) r0
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at h ⊢
    linarith
  have bad : ⟪x 1, x 1 - x 5⟫ ≤ ⟪x 0, x 1 - x 5⟫ → ⟪x 3, x 1 - x 5⟫ ≤ ⟪x 0, x 1 - x 5⟫ → ⟪x 1, x 1 - x 5⟫ ≤ ⟪x 4, x 1 - x 5⟫ → False := by
    intro m1 m2 m3
    linarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 m1), mul_nonneg (neg_pos.2 N.ha0).le (sub_nonneg.2 m3), mul_pos hb0 hp,
      mul_nonneg N.hh0.le (sub_nonneg.2 m2)]
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have m1 : ⟪x _, x 1 - x 5⟫ ≤ ⟪x _, x 1 - x 5⟫ := key_base m1
      have m2 : ⟪x _, x 1 - x 5⟫ ≤ ⟪x _, x 1 - x 5⟫ := key_base m2
      have m3 : ⟪x _, x 1 - x 5⟫ ≤ ⟪x _, x 1 - x 5⟫ := key_base m3
      have m4 : ⟪x _, x 1 - x 5⟫ ≤ ⟪x _, x 1 - x 5⟫ := key_base m4
      simp at m1 m2 m3 m4
      first
        | linarith
        | exact bad (by linarith) (by linarith) (by linarith)

/-- **Wall S1**: `s = 1` and `0 < q` only with `a ≤ h` and `⟪U, B⟫ = 0`. -/
def WallS1N (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  N.s = 1 → -N.a2 * (1 - N.h0) < -N.a0 * (1 - N.h2) → -N.a0 ≤ N.h0 ∧ ⟪x 3 - x 6, x 4 - x 6⟫ = 0

theorem wallS1_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (hg : N.a2 + N.h2 ≤ 1) : WallS1N x N := by
  intro hs hq
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hq' : 0 < g5 N := by unfold g5; linarith
  have hL : -N.a0 ≤ N.h0 := not_lt.1 fun h => s1_false_of_lt N hN hD.ha2 hD.hb0 hD.hOB hs h1 hg hq' h
  refine ⟨hL, le_antisymm hD.hOB.1 (not_lt.1 fun h => ?_)⟩
  exact hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj (s1_lex_of_ge N hD.hb0 hs h1 hq' hL h))

end geom

/-- The open statement `ChamberHA.StageGOpen29Q26` with one more hypothesis, the wall `WallS1N`. -/
def StageGOpen29Q27 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → WallS1N x N → False

theorem stageGOpen29Q26_of_Q27 (hQ : StageGOpen29Q27) : ChamberHA.StageGOpen29Q26 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA
    (wallS1_of N hI hD ha)

end Minimality.H29.TieS1
