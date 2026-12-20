module

public import Minimality.Type29WallOrd

/-!
# Type 29: T2' (`h = 1`, `s = 1`, `U ⊥ base`, `a ≤ 1`, `⟪x 0 - x 6, x 4 - x 6⟫ = 0`) (`HT468b`, `A177.txt` §3)

Single lex view `(-W, Q, 0)` where `W = P - u • D`, `u = b / a`, on rim `1235`
(`U = {0, 1, 2, 3}`, `Dn = {4, 5, 6, 7, 8}`).
Depths at `W`: `z1 = z5 = 0`, `z2 = (k - c) * ⟪W, W⟫ > 0`, `z3 = ⟪W, W⟫ > 0`,
so only the adjacent vertices `2` and `3` can peak.

Comparison with `TieS1b.wallS1b_of` (in `trees/Type29TieS1b.lean`):
* `TieS1.WallS1N` provides `a ≤ h` and `⟪U, B⟫ = 0`.
* `TieS1b.wallS1b_of` proves `h = 1` and `⟪U, C⟫ = 0`, and internally derives
  `z0 : ⟪x 0 - x 6, x 6 - x 4⟫ = 0`, though `WallS1bN` does not currently export `z0`.
  Here `tieS1c_lex` takes `z0 : ⟪x 0 - x 6, x 4 - x 6⟫ = 0` explicitly alongside
  `h = 1`, `s = 1`, `a ≤ 1`, `0 < q`, `⟪U, B⟫ = 0`, `⟪U, C⟫ = 0`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.TieS1c
open Minimality.H29.Edge34 Minimality.EdgeTie Minimality.SVC Minimality.SVCC Minimality.LexCell

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- Exact evaluation of `⟪(s0x_fac29 N.facets).N i, -(v0 • (x 4 - x 1) + v1 • (x 5 - x 1) + v2 • (x 3 - x 1))⟫`
    in terms of `ffp`. -/
private lemma inner_N_neg (N : NF29 x) (L : Lt N a b h c e k s t) (v0 v1 v2 : ℝ) (i : Fin 9) :
    ⟪(s0x_fac29 N.facets).N i, -(v0 • (x 4 - x 1) + v1 • (x 5 - x 1) + v2 • (x 3 - x 1))⟫ =
      N.D ^ 2 * ffp a b h c e k s t v0 v1 v2 i := by
  have hY : -(v0 • (x 4 - x 1) + v1 • (x 5 - x 1) + v2 • (x 3 - x 1)) = Y N v0 v1 v2 := by
    simp only [Y]
  rw [hY]
  have hY' : Y N v0 v1 v2 = (-v0) • (x 4 - x 1) + (-v1) • (x 5 - x 1) + (-v2) • (x 3 - x 1) := by
    simp only [Y]; module
  rw [hY', inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, facing_eq, facing_eq, facing_eq]
  have ha' : N.a0 = -a := by linarith [L.ha]
  have hb' : N.b0 = b := L.hb.symm
  have hh' : N.h0 = h := L.hh.symm
  have hc' : N.a2 = -c := by linarith [L.hc]
  have he' : N.b2 = -e := by linarith [L.he]
  have hk' : N.h2 = k := L.hk.symm
  have hs' : N.s = s := L.hs.symm
  have ht' : N.t = t := L.ht.symm
  fin_cases i
  · simp [slk_012, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_015, ffp, ha', hh', hc', hk']; ring
  · simp [slk_023, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_035, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_124, ffp, hb', hh', he', hk']; ring
  · simp [slk_1456, ffp, hh', hk']; ring
  · simp [slk_234, ffp, ha', hb', hh', hc', he', hk']; ring
  · simp [slk_346, ffp, ha', hb', hh', hc', he', hk', hs', ht']; ring
  · simp [slk_356, ffp, ha', hb', hh', hc', he', hk', hs', ht']; ring

/-- **T2' (`A177.txt` §3)**: on `h = 1`, `s = 1`, `a ≤ 1`, `0 < q`, `⟪U, B⟫ = ⟪U, C⟫ = 0`,
    and `⟪x 0 - x 6, x 4 - x 6⟫ = 0`, the view `(-W, Q, 0)` with `W = P - (b / a) • D`
    gives rim `1235` and proves `LexAny29 (s0x_fac29 N.facets)`. -/
theorem tieS1c_lex (N : NF29 x) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hh1 : h = 1) (hs1 : s = 1) (ha1 : a ≤ 1) (hq : 0 < a * (1 - k) - c * (1 - h))
    (hUB : ⟪x 3 - x 6, x 4 - x 6⟫ = 0) (hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0)
    (hz0 : ⟪x 0 - x 6, x 4 - x 6⟫ = 0) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  have hD2 : 0 < N.D ^ 2 := stageG_D2pos N
  set F := s0x_fac29 N.facets with hF
  set P : ℝ³ := x 4 - x 1 with hP_def
  set D : ℝ³ := x 5 - x 1 with hD_def
  set Q : ℝ³ := x 3 - x 1 with hQ_def
  have hDD : 0 < ⟪D, D⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hk1 : k < 1 := by
    rw [hh1] at hq
    have : 0 < a * (1 - k) := by linarith only [hq]
    have : 0 < 1 - k := pos_of_mul_pos_right this H.ha.le
    linarith
  have hck : c < k := by
    have hK := H.x0F4
    rw [hh1] at hK
    nlinarith only [hK, H.hk, ha1]
  have hg : 0 < 1 + c - k := by linarith only [H.hc, hk1]
  have hx06 : x 0 - x 6 = (x 3 - x 6) - a • P + b • D := by
    rw [hP_def, hD_def, N.x0, N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]
    rw [show N.a0 = -a by linarith [L.ha], ← L.hb, ← L.hh, hh1, ← L.hs, hs1]; module
  have hx2 : x 2 - x 1 = (-c) • P + (-e) • D + k • Q := by
    rw [hP_def, hD_def, hQ_def, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]
    rw [show N.a2 = -c by linarith [L.hc], show N.b2 = -e by linarith [L.he], ← L.hk]; module
  have hB_eq : x 4 - x 6 = (-t) • D := by
    rw [hD_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]
    rw [← L.hs, hs1, ← L.ht]; module
  have hC_eq : x 5 - x 6 = (-1 : ℝ) • P + (1 - t) • D := by
    rw [hP_def, hD_def, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]
    rw [← L.hs, hs1, ← L.ht]; module
  have hUD : ⟪x 3 - x 6, D⟫ = 0 := by
    have e := hUB
    rw [hB_eq, real_inner_smul_right] at e
    exact (mul_eq_zero.mp e).resolve_left (neg_ne_zero.2 H.ht.ne')
  have hUP : ⟪x 3 - x 6, P⟫ = 0 := by
    have e := hUC
    rw [hC_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hUD] at e
    linarith only [e]
  set u : ℝ := b / a with hu_def
  set W : ℝ³ := P - u • D with hW_def
  have hPD : ⟪P, D⟫ = u * ⟪D, D⟫ := by
    have e := hz0
    rw [hx06, inner_add_left, inner_sub_left, hUB, hB_eq,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right] at e
    have h1 : a * ⟪P, D⟫ = b * ⟪D, D⟫ := by
      have := (mul_eq_zero.mp (show (-t) * (-a * ⟪P, D⟫ + b * ⟪D, D⟫) = 0 by linarith only [e])).resolve_left
        (neg_ne_zero.2 H.ht.ne')
      linarith only [this]
    rw [hu_def, div_mul_eq_mul_div, eq_div_iff H.ha.ne']; linarith only [h1]
  have hu0 : 0 < u := div_pos H.hb H.ha
  have hu1 : u < 1 - t := by
    have h8 := H.x0F8
    rw [hh1, hs1] at h8
    have : b < a * (1 - t) := by linarith only [h8]
    rw [hu_def, div_lt_iff₀ H.ha]; linarith only [this]
  have hWD : ⟪W, D⟫ = 0 := by rw [hW_def, inner_sub_left, real_inner_smul_left, hPD]; ring
  have hUW : ⟪x 3 - x 6, W⟫ = 0 := by rw [hW_def, inner_sub_right, real_inner_smul_right, hUP, hUD]; ring
  have hW_ne : W ≠ 0 := by
    intro h0
    have hP_eq : P = u • D := sub_eq_zero.mp h0
    have hpos : 0 < ⟪F.N 1, -P⟫ := by
      rw [hF, show -P = -((1 : ℝ) • (x 4 - x 1) + (0 : ℝ) • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1))
        by rw [hP_def]; module, inner_N_neg N L]
      refine mul_pos hD2 ?_; simp [ffp, hh1]
    have hzero : ⟪F.N 1, -P⟫ = 0 := by
      rw [hP_eq, inner_neg_right, real_inner_smul_right,
        edge_zero F 1 (by decide) (by decide), mul_zero, neg_zero]
    linarith
  have hWW : 0 < ⟪W, W⟫ := real_inner_self_pos.2 hW_ne
  have hPW : ⟪P, W⟫ = ⟪W, W⟫ := by
    have : P = W + u • D := by rw [hW_def]; abel
    rw [this, inner_add_left, real_inner_smul_left, real_inner_comm W D, hWD]; ring
  have hQW : ⟪Q, W⟫ = ⟪W, W⟫ := by
    have : Q = (x 3 - x 6) + P + t • D := by
      rw [hQ_def, hP_def, hD_def, N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]
      rw [← L.hs, hs1, ← L.ht]; module
    rw [this, inner_add_left, inner_add_left, real_inner_smul_left,
      hUW, hPW, real_inner_comm W D, hWD]; ring
  -- Facet signs at (-W, Q, 0)
  have hnegW : -W = -((1 : ℝ) • (x 4 - x 1) + (-u) • (x 5 - x 1) + (0 : ℝ) • (x 3 - x 1)) := by
    rw [hW_def, hP_def, hD_def]; module
  have hposQ : Q = -((0 : ℝ) • (x 4 - x 1) + (0 : ℝ) • (x 5 - x 1) + (-1 : ℝ) • (x 3 - x 1)) := by
    rw [hQ_def]; module
  have p0W : 0 < ⟪F.N 0, -W⟫ := by
    rw [hF, hnegW, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hh1]
    have hbu : a * u = b := by rw [hu_def]; field_simp [H.ha.ne']
    have : u * (-c + k * a) = k * b - u * c := by linear_combination k * hbu
    linarith only [this, H.he, mul_pos hu0 H.hc]
  have p1W : 0 < ⟪F.N 1, -W⟫ := by
    rw [hF, hnegW, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp, hh1]
  have z2W : ⟪F.N 2, -W⟫ = 0 := by
    rw [hF, hnegW, inner_N_neg N L]; simp only [ffp, hh1, Fin.isValue, Matrix.cons_val]
    have hbu : a * u = b := by rw [hu_def]; field_simp [H.ha.ne']
    have : 1 * (b * (1 - k) - -e * (1 - 1)) + -u * (-c * (1 - 1) - -a * (1 - k)) =
        (1 - k) * (b - a * u) := by ring
    rw [this, hbu]; ring
  have p2Q : 0 < ⟪F.N 2, Q⟫ := by
    rw [hF, hposQ, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]
    exact add_pos (mul_pos H.ha H.he) (mul_pos H.hc H.hb)
  have z3W : ⟪F.N 3, -W⟫ = 0 := by
    rw [hF, hnegW, inner_N_neg N L]; simp only [ffp, hh1, Fin.isValue, Matrix.cons_val]
    have hbu : a * u = b := by rw [hu_def]; field_simp [H.ha.ne']
    have : 1 * (1 - b - 1) + (-u + 0) * -a = a * u - b := by ring
    rw [this, hbu]; ring
  have p3Q : 0 < ⟪F.N 3, Q⟫ := by
    rw [hF, hposQ, inner_N_neg N L]; refine mul_pos hD2 ?_; simp [ffp]; exact H.ha
  have n4W : ⟪F.N 4, -W⟫ < 0 := by
    rw [hF, hnegW, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]
    exact mul_pos hu0 H.hk
  have z5W : ⟪F.N 5, -W⟫ = 0 := by
    rw [hF, hnegW, inner_N_neg N L]; simp [ffp]
  have n5Q : ⟪F.N 5, Q⟫ < 0 := by
    rw [hF, hposQ, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]
  have n6W : ⟪F.N 6, -W⟫ < 0 := by
    rw [hF, hnegW, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp]
    nlinarith only [H.he, mul_pos hu0 hg]
  have n7W : ⟪F.N 7, -W⟫ < 0 := by
    rw [hF, hnegW, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp, hs1]; exact H.ht
  have n8W : ⟪F.N 8, -W⟫ < 0 := by
    rw [hF, hnegW, inner_N_neg N L]; refine mul_neg_of_pos_of_neg hD2 ?_; simp [ffp, hs1]
    linarith only [hu1]
  obtain ⟨i, j, l, r', hij, hjl, hlr, hr4, hc⟩ := exists_sep F hn (k := 4) (by norm_num)
    (c := (![1, 2, 3, 5] : ZMod 4 → Fin 7))
    (by have h : Function.Injective (![1, 2, 3, 5] : Fin 4 → Fin 7) := by decide
        exact h) (U := {0, 1, 2, 3}) (Dn := {4, 5, 6, 7, 8})
    (by unfold S0xCycUD; decide) (-W) Q 0
    (by
      intro idx hi
      fin_cases idx <;> first
        | exact absurd hi (by decide)
        | exact Or.inl p0W
        | exact Or.inl p1W
        | exact Or.inr ⟨z2W, Or.inl p2Q⟩
        | exact Or.inr ⟨z3W, Or.inl p3Q⟩)
    (by
      intro idx hi
      fin_cases idx <;> first
        | exact absurd hi (by decide)
        | exact Or.inl (neg_pos.2 n4W)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact z5W, Or.inl (neg_pos.2 n5Q)⟩
        | exact Or.inl (neg_pos.2 n6W)
        | exact Or.inl (neg_pos.2 n7W)
        | exact Or.inl (neg_pos.2 n8W))
  -- Depths at W (since simp strips negation from -W): z1 = z5 = 0 < z2 = (k-c)*WW, z3 = WW
  have z12 : ⟪x 1, W⟫ < ⟪x 2, W⟫ := by
    have : 0 < ⟪x 2 - x 1, W⟫ := by
      rw [hx2, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, hPW, real_inner_comm W D, hWD, hQW]
      have : 0 < (k - c) * ⟪W, W⟫ := mul_pos (sub_pos.2 hck) hWW
      linarith only [this]
    rw [inner_sub_left] at this; linarith
  have z13 : ⟪x 1, W⟫ < ⟪x 3, W⟫ := by
    have : 0 < ⟪x 3 - x 1, W⟫ := by rw [← hQ_def, hQW]; exact hWW
    rw [inner_sub_left] at this; linarith
  have z51 : ⟪x 5, W⟫ = ⟪x 1, W⟫ := by
    have : ⟪x 5 - x 1, W⟫ = 0 := by rw [← hD_def, real_inner_comm W D, hWD]
    rw [inner_sub_left] at this; linarith
  have : i = 0 ∧ j = 1 ∧ l = 2 ∧ r' = 3 := by omega
  rcases this with ⟨rfl, rfl, rfl, rfl⟩
  rcases hc with hc | hc <;>
  · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
    have m1 := key_base m1; have m2 := key_base m2; have m3 := key_base m3; have m4 := key_base m4
    simp at m1 m2 m3 m4; linarith

end geom

section wall
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie Minimality.H29.TieKC Minimality.H29.WallOrd
variable {x : Fin 7 → ℝ³}

/-- **Wall Q1**: `q ≤ 0` at `s = 1`. -/
def WallQ1N (N : NF29 x) : Prop := N.s = 1 → -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0)

theorem wallQ1_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (hW : TieS1.WallS1N x N) (hW' : TieS1b.WallS1bN x N) : WallQ1N N := by
  intro hs
  by_contra hq
  push Not at hq
  have no : ¬ LexAny29 (s0x_fac29 N.facets) := fun h => hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj h)
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have hq' : 0 < g5 N := by unfold g5; linarith
  obtain ⟨hL, hUB⟩ := hW hs hq
  obtain ⟨hh, hUC⟩ := hW' hs hq
  have z0 : ⟪x 0 - x 6, x 4 - x 6⟫ = 0 := by
    have e : x 4 - x 6 = -(x 6 - x 4) := by abel
    rw [e, inner_neg_right, neg_eq_zero]
    rcases lt_trichotomy 0 ⟪x 0 - x 6, x 6 - x 4⟫ with h | h | h
    · exact (no (TieS1b.t2_A N hs hq' hUB h)).elim
    · exact h.symm
    · exact (no (TieS1b.t2_B N hD.hb0 hs h1 hq' hUB h)).elim
  exact no (tieS1c_lex N ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N hD.ha2 hD.hb0) hh hs (by linarith) (by linarith) hUB hUC z0)

/-- The open statement `WallOrd.StageGOpen29Q37` with one more hypothesis, the wall `WallQ1N`. -/
def StageGOpen29Q38 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ Transport.RegionTrN N → ChamberB.WallBN N → ChamberJ.WallJN N → TieS1b.WallS1bN x N → ¬ FarRegion.RegionFarN N → ¬ MoveRegion.RegionMoveN N → ¬ PlanarRegion.RegionPlanarN N → WallKCN N → WallOrdN N → WallQ1N N → False

theorem stageGOpen29Q37_of_Q38 (hQ : StageGOpen29Q38) : WallOrd.StageGOpen29Q37 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG hTr hWB hWJ hWT hFR hMR hPl hKC hOr
    (wallQ1_of N hI hD hWS hWT)

end wall

end Minimality.H29.TieS1c
