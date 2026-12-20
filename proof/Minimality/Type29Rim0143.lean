module

public import Minimality.Type29Rim0235

/-!
# Type 29: the rim 0143 in the plane of the facet 346

The mirror image of `Type29Rim0235`.  Views in the plane of 346: `U + w B`, `U = x3 - x6`, `B = x4 - x6`.
`t (x1 - x0) + (F07 - t) (x1 - x4) = -t h U + (b + t h) B` (no `x5 - x6`), where `F07 - t = t a + (s - 1) b - t h`.
The rows 1, 0 and 1, 4 at `U + w B` and the row 3, 4 at `t h U + (w (b + t h) + δ) B` add up to `⟪U, B⟫ (b + w b + δ) - δ |B|² < 0`.
The two views lie in the cone of 0143 when `w` satisfies five linear inequalities (`RegionW12`).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.Rim0143
open Minimality.H29.Edge34 Minimality.H29.Edge36

/-- **Region W12.**  The facets 035, 012, 124 at the ratio `w`, the facets 015, 023 at the ratio `w (b + t h) / (t h)`. -/
structure RegionW12 (a b h c e k s t w : ℝ) : Prop where
  hw : 0 < w
  g3 : (1 - t) * a - s * b - s * h + s < w * (t * a - (s - 1) * (1 - b - h))
  g0 : a * e + b * c < s * (k * b + h * e) + t * (k * a - h * c) + w * ((s - 1) * (k * b + h * e) + t * (k * a - h * c))
  g4 : e < k * t * (1 + w)
  g1 : w * (b + t * h) * (s - 1) < t * (a - h * s)
  g2 : 0 < t * h * (s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c)) +
    w * (b + t * h) * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))

section geom
variable {x : Fin 7 → ℝ³}

theorem w12_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t w : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hs1 : 1 ≤ s)
    (T : 0 < s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c)) (R : RegionW12 a b h c e k s t w) : False := by
  obtain ⟨hw, g3, g0, g4, g1, g2⟩ := R
  have hb := H.hb
  have hh := H.hh
  have hs := H.hs
  have ht := H.ht
  have hs0 := sub_nonneg.2 hs1
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hY2 := H.x2F7
  have hH : 0 < k * b + h * e := add_pos (mul_pos H.hk hb) (mul_pos hh H.he)
  have hth := mul_pos ht hh
  have hbw := mul_pos hb hw
  have g0B : 0 < (s - 1) * (k * b + h * e) + t * (k * a - h * c) := add_pos_of_nonneg_of_pos (mul_nonneg hs0 hH.le) (mul_pos ht H.x0F4)
  have e1 : 0 < (a - h * s) - w * (h * (s - 1)) := by
    have p : 0 < t * ((a - h * s) - w * (h * (s - 1))) := by linarith [mul_nonneg hbw.le hs0]
    exact (mul_pos_iff_of_pos_left ht).1 p
  have e2 : 0 < (s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c)) +
      w * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))) := by
    rcases le_total 0 ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))) with h2 | h2
    · exact add_pos_of_pos_of_nonneg T (mul_nonneg hw.le h2)
    · have p : 0 < t * h * ((s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c)) +
          w * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))) := by
        linarith [mul_nonneg hbw.le (neg_nonneg.2 h2)]
      exact (mul_pos_iff_of_pos_left hth).1 p
  have hm : 0 ≤ t * a + (s - 1) * b - t * h := by
    have p1 := mul_nonneg hs0 hb.le
    have p2 : 0 ≤ w * (b + t * h) * (s - 1) := mul_nonneg (mul_nonneg hw.le (add_pos hb hth).le) hs0
    linarith [mul_nonneg hth.le hs0]
  have hwY := mul_pos hw hY2
  have hwS := mul_pos hw hsg
  -- the rows at `U + w B`
  have r1 : ∀ j, 0 ≤ ⟪x (rimPair 0 j).1 - x (rimPair 0 j).2, Y N (s + w * (s - 1)) (t + w * t) (-1)⟫ := by
    refine row_gen N hN ha2 hb0 L 0 (v := ![s + w * (s - 1), t + w * t, -1]) (d := ![0, 0, 1]) (fun i => ?_)
    fin_cases i
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; exact ht
    · left; simp [rimSgn, ffp]; linarith
  -- the row 3, 4 further towards the edge 46
  obtain ⟨δ, hδ, d1, d2, -⟩ := small_step (-(h * (s - 1))) ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))) 0 0 0 0
    (mul_pos hh (sub_pos.2 g1)) g2 one_pos one_pos one_pos one_pos
  have hbδ : 0 < b * w + δ := add_pos hbw hδ
  have r2 : 0 ≤ ⟪x 3 - x 4, Y N (t * h * (s + w * (s - 1)) + (b * w + δ) * (s - 1)) (t * h * (t + w * t) + (b * w + δ) * t) (-(t * h))⟫ := by
    have k0 := mul_pos hth (sub_pos.2 g0)
    have k0' := mul_pos hbδ g0B
    have k3 := mul_pos hth (sub_pos.2 g3)
    have k3' : 0 < (b * w + δ) * (t * a - (s - 1) * (1 - b - h)) := by
      refine mul_pos hbδ ((mul_pos_iff_of_pos_left hw).1 ?_)
      linarith [H.x0F8]
    have k4 := mul_pos hth (sub_pos.2 g4)
    have k4' := mul_pos hbδ (mul_pos H.hk ht)
    have k6 := mul_pos hth (add_pos hY2 hwY)
    have k6' := mul_pos hbδ hY2
    have k8 := mul_pos hth hwS
    have k8' := mul_pos hbδ hsg
    refine row_gen N hN ha2 hb0 L 0 (v := ![t * h * (s + w * (s - 1)) + (b * w + δ) * (s - 1), t * h * (t + w * t) + (b * w + δ) * t, -(t * h)]) (d := ![0, 0, 1]) (fun i => ?_) 3
    fin_cases i
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; exact ht
    · left; simp [rimSgn, ffp]; linarith
  have r10 := r1 0
  have r14 := r1 1
  simp only [show rimPair 0 0 = (1, 0) from rfl, show rimPair 0 1 = (1, 4) from rfl] at r10 r14
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h0 : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by simpa [rimCpt] using coord N L 0
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have comb : t • (x 1 - x 0) + (t * a + (s - 1) * b - t * h) • (x 1 - x 4) = (-(t * h)) • (x 3 - x 6) + (b + t * h) • (x 4 - x 6) := by
    rw [h36, h46, show x 1 - x 0 = -(x 0 - x 1) by abel, show x 1 - x 4 = -(x 4 - x 1) by abel, h0]; module
  have y1 : Y N (s + w * (s - 1)) (t + w * t) (-1) = (x 3 - x 6) + w • (x 4 - x 6) := by rw [h36, h46]; unfold Y; module
  have y2 : Y N (t * h * (s + w * (s - 1)) + (b * w + δ) * (s - 1)) (t * h * (t + w * t) + (b * w + δ) * t) (-(t * h)) =
      (t * h) • (x 3 - x 6) + (w * (b + t * h) + δ) • (x 4 - x 6) := by rw [h36, h46]; unfold Y; module
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have p1 := add_nonneg (mul_nonneg ht.le r10) (mul_nonneg hm r14)
  rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, comb, y1] at p1
  rw [y2, show x 3 - x 4 = (x 3 - x 6) + (-1 : ℝ) • (x 4 - x 6) by module] at r2
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at p1 r2
  rw [real_inner_comm (x 3 - x 6) (x 4 - x 6)] at p1 r2
  linarith [mul_nonneg hb.le (neg_nonneg.2 hUB), mul_nonneg hbw.le (neg_nonneg.2 hUB), mul_nonneg hδ.le (neg_nonneg.2 hUB), mul_pos hδ hBB]

/-- `RegionW12` for some ratio `w`, in the letters of the normal form. -/
def RegionW12N (N : NF29 x) : Prop := 1 ≤ N.s ∧ ∃ w, RegionW12 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t w

theorem regionW12_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x) (R : RegionW12N N) : False := by
  obtain ⟨hs1, w, R⟩ := R
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have i1 := inside N L (i := 2) (j := 3) (p := 6) (by decide) (by decide)
  simp [ffp, rimCpt] at i1
  exact w12_false N hN hOB ha2 hb0 L (cvx_of N ha2 hb0) hs1 (by linarith) R

end geom

/-- The open statement `Rim0235.StageGOpen29Q18` with one more hypothesis, the negation of `RegionW12N`. -/
def StageGOpen29Q19 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ RegionW12N N → False

theorem stageGOpen29Q18_of_Q19 (hQ : StageGOpen29Q19) : Rim0235.StageGOpen29Q18 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11
    (fun R => regionW12_false N hI hD.ha2 hD.hb0 hD.hOB R)

end Minimality.H29.Rim0143
