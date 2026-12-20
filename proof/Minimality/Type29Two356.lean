module

public import Minimality.Type29Rim0143

/-!
# Type 29: two rims in the plane of the facet 356

Views `U + w C`, `U = x3 - x6`, `C = x5 - x6`: the rim 0235 at `w1 ≤ w2`, the rim 1235 at `w3` (beyond the facets 012 and 015).
`F28 (x0 - x2) + (F28 - F08) (x2 - x3) = -A U + (A + F23) C` has no `x4 - x6`; `A = F28 (1 - h) + F08 (k - 1)`.
The rows 0, 2 at `w1` and 2, 3 at `w3` with these weights, and the row 3, 5 (`U - C`) at `w2` with the weight `A`: no `|U|²` is left, and the
coefficients of `|C|²` and `⟪U, C⟫` have the signs of the conditions `CC` and `UC`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.Two356
open Minimality.H29.Edge34 Minimality.H29.Rim0235 Minimality.H29.RimCerts12

/-- **Region W13**, with the three ratios `w1 ≤ w2 < w3`. -/
structure RegionW13 (a b h c e k s t w1 w2 w3 : ℝ) : Prop where
  hu1 : 0 ≤ s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hq : a * (1 - k) - c * (1 - h) < 0
  hm : (1 - t) * a - s * b - s * h + s ≤ (1 - t) * c + s * e - s * k + s
  hA : 0 ≤ ((1 - t) * c + s * e - s * k + s) * (1 - h) + ((1 - t) * a - s * b - s * h + s) * (k - 1)
  g6 : t * (1 + c - k) - (s - 1) * e < w1 * (e * s + (1 + c - k) * (1 - t))
  g4 : k * t - e < w1 * ((1 - t) * k)
  h12 : w1 ≤ w2
  l0 : s * (k * b + h * e) + t * (k * a - h * c) - (a * e + b * c) + w2 * (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) < 0
  l1 : h * s * (1 + w2) < a
  r0 : 0 < s * (k * b + h * e) + t * (k * a - h * c) - (a * e + b * c) + w3 * (s * (k * b + h * e) - (1 - t) * (k * a - h * c))
  r1 : a < h * s * (1 + w3)
  CC : (s + t - 1) * (((((1 - t) * c + s * e - s * k + s) * (1 - h) + ((1 - t) * a - s * b - s * h + s) * (k - 1)) + (a * e + a * (1 - k) - c * (1 - b - h))) * w1 -
      (((1 - t) * c + s * e - s * k + s) * (1 - h) + ((1 - t) * a - s * b - s * h + s) * (k - 1)) * w2) +
    (((1 - t) * c + s * e - s * k + s) - ((1 - t) * a - s * b - s * h + s)) * (w3 - w1) * (t * (1 + c - k) - (s - 1) * e) < 0
  UC : 0 ≤ (a * e + a * (1 - k) - c * (1 - b - h)) + (((1 - t) * c + s * e - s * k + s) * (1 - h) + ((1 - t) * a - s * b - s * h + s) * (k - 1)) * (w2 - w1) +
    (((1 - t) * c + s * e - s * k + s) - ((1 - t) * a - s * b - s * h + s)) * (w3 - w1) * (k - 1)

section geom
variable {x : Fin 7 → ℝ³}

theorem w13_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t w1 w2 w3 : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hg : k ≤ 1 + c)
    (T : 0 < s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c)) (R : RegionW13 a b h c e k s t w1 w2 w3) : False := by
  obtain ⟨hu1, hq, hm, hA, g6, g4, h12, l0, l1, r0, r1, CC, UC⟩ := R
  have hs := H.hs
  have ht := H.ht
  have hk0 := H.hk
  have ht0 : 0 < 1 - t := sub_pos.2 ht1
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hg0 : 0 ≤ 1 + c - k := by linarith
  have hP : 0 < e * s + (1 + c - k) * (1 - t) := add_pos_of_pos_of_nonneg (mul_pos H.he hs) (mul_nonneg hg0 ht0.le)
  have hC2 := F8_aux H ht1 h1 hq
  have hhs := mul_pos H.hh hs
  have h08 := H.x0F8
  have h28 := H.x2F8
  have hw1 : 0 < w1 := by
    by_contra hcon
    linarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hcon)) hP.le, H.x2F7]
  have h23 : w2 < w3 := by
    have p : 0 < h * s * (w3 - w2) := by linarith
    exact sub_pos.1 ((mul_pos_iff_of_pos_left hhs).1 p)
  have hktp := mul_pos ht0 hk0
  -- the rows of 0235
  have rL : ∀ w, w1 ≤ w → w ≤ w2 → ∀ j, 0 ≤ ⟪x (rimPair12 4 j).1 - x (rimPair12 4 j).2, Y N (s + w * s) (t + w * (t - 1)) (-1)⟫ := by
    intro w hwa hwb
    have hw : 0 < w := lt_of_lt_of_le hw1 hwa
    have m0 := mul_nonneg (sub_nonneg.2 hwb) hu1
    have m1 := mul_nonneg (sub_nonneg.2 hwb) hhs.le
    have m2 := mul_pos hw hC2
    have m3 := mul_pos hw h08
    have m4 := mul_nonneg (sub_nonneg.2 hwa) hktp.le
    have m6 := mul_nonneg (sub_nonneg.2 hwa) hP.le
    have m7 := mul_pos hw hsg
    refine row_gen12 N hN ha2 hb0 L 4 (v := ![s + w * s, t + w * (t - 1), -1]) (d := ![1, 0, 0]) (fun i => ?_)
    fin_cases i
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]
    · left; simp [rimSgn12, ffp]; linarith
    · left; simp [rimSgn12, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn12, ffp]; ring
      · simp [rimSgn12, ffp]; exact ht1
  -- the row 2, 3 of 1235
  have r23 : 0 ≤ ⟪x 2 - x 3, Y N (s + w3 * s) (t + w3 * (t - 1)) (-1)⟫ := by
    have hw : 0 < w3 := by linarith
    have hwa : 0 ≤ w3 - w1 := by linarith
    have m2 := mul_pos hw hC2
    have m3 := mul_pos hw h08
    have m4 := mul_nonneg hwa hktp.le
    have m6 := mul_nonneg hwa hP.le
    have m7 := mul_pos hw hsg
    refine row_gen N hN ha2 hb0 L 1 (v := ![s + w3 * s, t + w3 * (t - 1), -1]) (d := ![1, 0, 0]) (fun i => ?_) 1
    fin_cases i
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; exact ht1
  have r02 := rL w1 le_rfl h12 0
  have r35 := rL w2 h12 le_rfl 3
  simp only [show rimPair12 4 0 = (0, 2) from rfl, show rimPair12 4 3 = (3, 5) from rfl] at r02 r35
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by simpa [rimCpt] using coord N L 2
  have h0 : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by simpa [rimCpt] using coord N L 0
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have v23 : (s + t - 1) • (x 2 - x 3) = ((s + t - 1) * (k - 1)) • (x 3 - x 6) + ((1 - t) * c + s * e - s * k + s) • (x 4 - x 6) +
      (t * (1 + c - k) - (s - 1) * e) • (x 5 - x 6) := by
    rw [h36, h46, h56, show x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) by abel, h2]; module
  have comb : ((1 - t) * c + s * e - s * k + s) • (x 0 - x 2) + (((1 - t) * c + s * e - s * k + s) - ((1 - t) * a - s * b - s * h + s)) • (x 2 - x 3) =
      (-(((1 - t) * c + s * e - s * k + s) * (1 - h) + ((1 - t) * a - s * b - s * h + s) * (k - 1))) • (x 3 - x 6) +
      ((((1 - t) * c + s * e - s * k + s) * (1 - h) + ((1 - t) * a - s * b - s * h + s) * (k - 1)) + (a * e + a * (1 - k) - c * (1 - b - h))) • (x 5 - x 6) := by
    rw [h36, h56, show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel, show x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) by abel, h2, h0]; module
  have yw : ∀ w, Y N (s + w * s) (t + w * (t - 1)) (-1) = (x 3 - x 6) + w • (x 5 - x 6) := by
    intro w; rw [h36, h56]; unfold Y; module
  rw [yw] at r02 r35 r23
  have hm' := sub_nonneg.2 hm
  have hw31 : 0 ≤ w3 - w1 := by linarith
  -- rows 0, 2 and 2, 3
  have p1 := add_nonneg (mul_nonneg h28.le r02) (mul_nonneg hm' r23)
  have split : ⟪x 2 - x 3, (x 3 - x 6) + w3 • (x 5 - x 6)⟫ = ⟪x 2 - x 3, (x 3 - x 6) + w1 • (x 5 - x 6)⟫ + (w3 - w1) * ⟪x 2 - x 3, x 5 - x 6⟫ := by
    simp only [inner_add_right, real_inner_smul_right]; ring
  rw [split, mul_add, ← add_assoc, ← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, comb] at p1
  have p2 : (s + t - 1) * ⟪x 2 - x 3, x 5 - x 6⟫ = (s + t - 1) * (k - 1) * ⟪x 3 - x 6, x 5 - x 6⟫ + ((1 - t) * c + s * e - s * k + s) * ⟪x 4 - x 6, x 5 - x 6⟫ +
      (t * (1 + c - k) - (s - 1) * e) * ⟪x 5 - x 6, x 5 - x 6⟫ := by
    rw [← real_inner_smul_left, v23, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  rw [show x 3 - x 5 = (x 3 - x 6) + (-1 : ℝ) • (x 5 - x 6) by module] at r35
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at p1 r35
  rw [real_inner_comm (x 3 - x 6) (x 5 - x 6)] at p1 r35
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hCC : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  generalize ⟪x 2 - x 3, x 5 - x 6⟫ = q23 at p1 p2
  generalize ⟪x 3 - x 6, x 5 - x 6⟫ = uc at *
  generalize ⟪x 4 - x 6, x 5 - x 6⟫ = bc at *
  generalize ⟪x 3 - x 6, x 3 - x 6⟫ = uu at *
  generalize ⟪x 5 - x 6, x 5 - x 6⟫ = cc at *
  clear comb split v23 h2 h0 h36 h46 h56 h6 yw rL hC2 l0 l1 r0 r1 g6 g4 T
  generalize a * e + a * (1 - k) - c * (1 - b - h) = F23 at *
  generalize ((1 - t) * c + s * e - s * k + s) * (1 - h) + ((1 - t) * a - s * b - s * h + s) * (k - 1) = A at *
  generalize t * (1 + c - k) - (s - 1) * e = Y2 at *
  generalize (1 - t) * c + s * e - s * k + s = F28 at *
  generalize (1 - t) * a - s * b - s * h + s = F08 at *
  have t1 := mul_nonneg hsg.le p1
  have t2 := mul_nonneg (mul_nonneg hsg.le hA) r35
  have t3 : (F28 - F08) * (w3 - w1) * ((s + t - 1) * q23) = (F28 - F08) * (w3 - w1) * ((s + t - 1) * (k - 1) * uc + F28 * bc + Y2 * cc) := by rw [p2]
  have t4 := mul_nonneg (mul_nonneg (mul_nonneg hm' hw31) h28.le) (neg_nonneg.2 hBC)
  have t5 := mul_pos (neg_pos.2 CC) hCC
  have t6 := mul_nonneg (mul_nonneg hsg.le UC) (neg_nonneg.2 hUC)
  linarith

/-- `RegionW13` for some ratios, in the letters of the normal form. -/
def RegionW13N (N : NF29 x) : Prop := ∃ w1 w2 w3, RegionW13 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t w1 w2 w3

theorem regionW13_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (ht1 : N.t < 1) (h1 : N.h0 ≤ 1) (hg : N.a2 + N.h2 ≤ 1) (R : RegionW13N N) : False := by
  obtain ⟨w1, w2, w3, R⟩ := R
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have i1 := inside N L (i := 2) (j := 3) (p := 6) (by decide) (by decide)
  simp [ffp, rimCpt] at i1
  exact w13_false N hN hOB ha2 hb0 L (cvx_of N ha2 hb0) ht1 h1 (by linarith) (by linarith) R

end geom

/-- The open statement `Rim0143.StageGOpen29Q19` with one more hypothesis, the negation of `RegionW13N`. -/
def StageGOpen29Q20 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ RegionW13N N → False

theorem stageGOpen29Q19_of_Q20 (hQ : StageGOpen29Q20) : Rim0143.StageGOpen29Q19 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12
    (fun R => regionW13_false N hI hD.ha2 hD.hb0 hD.hOB ht (Minimality.SlabH0.h0_le_one N hI hD) ha R)

end Minimality.H29.Two356
