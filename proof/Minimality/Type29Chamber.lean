module

public import Minimality.Type29Edge23

/-!
# Type 29: walls of the chamber

Simple inequalities that hold on the whole open region.  They use no new view: each one follows from the cells, the edge cells and the region of the edge 34 that are already closed.
Letters: `a = -a0`, `b = b0`, `h = h0`, `c = -a2`, `e = -b2`, `k = h2`;  `q = a (1 - k) - c (1 - h)`,  `J = a (k - 1) - h c`,  `H = b k + h e`,  `M = a e + b c`.

* `q ≤ 0` unless `s = 1`: cell V for `s < 1`, the edge cell `E15a2` for `1 < s`.
* `h < k` unless `s = 1` or `h = k = 1`: `k q = (1 - k) (k a - h c) + c (h - k)`.
* `1 < s` if `J ≤ 0`, `q ≤ 0`, `h < a`, `H < M`: there `D3 = (s - 1) (a e - b J) + (a - h) t q < 0` for `s ≤ 1` and `q < 0`, the region `Region34`.
  For `q = 0` look along the edge 15 with a tilt: the row `3, 4` of the rim 0143 is `0 ≤ ⟪P, x1 - x5⟫`, `P = x3 - x4`.  If `z5 ≤ z6` at `P`, then `OB6` refutes it.
  If `z6 ≤ z5`, then also `z0 ≤ z5`, and the direction `F8(x0) (x1 - x5) + s (x5 - x0)` has `F8 = 0` and `F7 = (s + t - 1)(a - h s) > 0`, which `OB6` refutes.
* `h ≤ a` if `0 ≤ J`: `h c ≤ a (k - 1) ≤ a c`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.Chamber
open Minimality.H29.Edge34 Minimality.EdgeTie

/-- **The walls of the chamber.** -/
structure Walls (a b h c e k s : ℝ) : Prop where
  hq : s ≠ 1 → a * (1 - k) ≤ c * (1 - h)
  hk : s ≠ 1 → h < k ∨ h = 1 ∧ k = 1
  hs : h < a → b * k + h * e < a * e + b * c → a * (k - 1) ≤ h * c → a * (1 - k) ≤ c * (1 - h) → 1 < s
  ha : h * c ≤ a * (k - 1) → h ≤ a

section geom
variable {x : Fin 7 → ℝ³}

/-- `Walls` in the letters of the normal form. -/
def WallsN (N : NF29 x) : Prop := Walls (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s

/-- **The tie `q = 0`**: not with `s ≤ 1`, `h < a`, `H < M`.  The view along the edge 15. -/
theorem q0_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (h1 : h ≤ 1) (hL : h < a)
    (hM : N.h2 * N.b0 - N.h0 * N.b2 < N.a0 * N.b2 - N.a2 * N.b0) (hq : a * (1 - k) = c * (1 - h)) (hs1 : s ≤ 1) : False := by
  have ha := H.ha
  have hs := H.hs
  have ht := H.ht
  have hk1 : k ≤ 1 := by
    have j : 0 ≤ a * (1 - k) := by rw [hq]; exact mul_nonneg H.hc.le (sub_nonneg.2 h1)
    linarith [nonneg_of_mul_nonneg_right j ha]
  have r : 0 ≤ ⟪x 3 - x 4, Y N 0 1 0⟫ := by
    have hM0 : 0 < a * e + b * c := add_pos (mul_pos ha H.he) (mul_pos H.hb H.hc)
    have i1 := mul_pos (add_pos ha H.hh) (sub_pos.2 hL)
    have i2 := mul_pos hM0 (sub_pos.2 hL)
    have i3 := mul_pos ht (sub_pos.2 hL)
    have i5 := mul_pos ha (sub_pos.2 hL)
    have i4 : a * (b * (1 - k) + e * (1 - h)) + h * (a * e + b * c) = a * e + b * c := by linear_combination b * hq
    refine row_gen N hN ha2 hb0 L 0 (v := ![0, 1, 0]) (d := ![2 * a, 0, -(a + h)]) (fun i => ?_) 3
    fin_cases i
    · left; simp [rimSgn, ffp]; linarith [H.x0F4]
    · right; constructor
      · simp [rimSgn, ffp]
      · simp [rimSgn, ffp]; linarith
    · right; constructor
      · simp [rimSgn, ffp]; linarith
      · simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith [H.hk]
    · right; constructor
      · simp [rimSgn, ffp]
      · simp [rimSgn, ffp]; linarith [H.hh]
    · left; simp [rimSgn, ffp]; linarith [H.hc]
    · right; constructor
      · simp [rimSgn, ffp]; linarith
      · simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
  rcases cases34 N hN hOB (by rw [← L.hh, ← L.ha]; exact hL) hM with ⟨hC, h05⟩ | ⟨hC, -⟩
  · have hhs : h * s < a := by linarith [mul_nonneg H.hh.le (sub_nonneg.2 hs1)]
    have hsg : 0 < s + t - 1 := by linarith [H.hst]
    have d1 := diff_Y N L 0 5
    simp [rimCpt] at d1
    rw [← neg_sub (x 0) (x 5)] at d1
    have k1 : 0 ≤ ⟪x 3 - x 4, Y N (s * (-a)) (((1 - t) * a - s * b - s * h + s) + s * (b - 1)) (s * h)⟫ := by
      have e1 : Y N (s * (-a)) (((1 - t) * a - s * b - s * h + s) + s * (b - 1)) (s * h) =
          ((1 - t) * a - s * b - s * h + s) • Y N 0 1 0 + s • Y N (-a) (b - 1) h := by unfold Y; module
      rw [e1, d1, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right, real_inner_comm (x 0 - x 5) (x 3 - x 4)]
      exact add_nonneg (mul_nonneg H.x0F8.le r) (mul_nonneg hs.le (by linarith))
    have e8 : ffp a b h c e k s t (s * (-a)) (((1 - t) * a - s * b - s * h + s) + s * (b - 1)) (s * h) 8 = 0 := by simp [ffp]; ring
    have e7 : ffp a b h c e k s t (s * (-a)) (((1 - t) * a - s * b - s * h + s) + s * (b - 1)) (s * h) 7 = (s + t - 1) * (a - h * s) := by
      simp [ffp]; ring
    have p := mul_pos hs H.hh
    exact absurd k1 (not_le.2 (sep N hOB L H p.le e8.le (Or.inl p) (by rw [e7]; exact mul_nonneg (mul_nonneg hsg.le (by linarith)) hC)))
  · have w := sep N hOB L H (w0 := 0) (w1 := 1) (w2 := 0) le_rfl (by simp [ffp]; linarith) (Or.inr (by simp [ffp]; linarith))
      (by simp only [ffp]; simp; nlinarith [mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 hC)])
    linarith

/-- `q ≤ 0` off the plane `s = 1`. -/
theorem g5_nonpos (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (hC : ¬ StageGCells N) (ht1 : N.t < 1)
    (h1 : N.h0 ≤ 1) (hg : N.a2 + N.h2 ≤ 1) (hs : N.s ≠ 1) : g5 N ≤ 0 := by
  by_contra hq
  push Not at hq
  have hq' := hq
  unfold g5 at hq'
  have hgl : N.a2 + N.h2 < 1 := by
    refine lt_of_le_of_ne hg fun h => ?_
    rw [show 1 - N.h2 = N.a2 by linarith] at hq'
    nlinarith [mul_nonneg (neg_pos.2 hD.ha2).le (sub_nonneg.2 h1), mul_pos (neg_pos.2 N.ha0) (neg_pos.2 hD.ha2)]
  rcases lt_or_gt_of_ne hs with h | h
  · exact hC (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, ht1, hq, hgl⟩)))))
  · refine (Minimality.EdgeStrata.no_edge_cell_live_of_nopert N hN hD).2.2.2.2.2.2 ⟨?_, ?_⟩
    · rw [facing_eq, slk15_2]; exact mul_pos (stageG_D2pos N) hq
    · rw [facing_eq, slk15_7]; exact mul_pos (stageG_D2pos N) (sub_pos.2 h)

theorem walls_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (hC : ¬ StageGCells N) (ht1 : N.t < 1)
    (hg : N.a2 + N.h2 ≤ 1) : WallsN N := by
  have h1 := Minimality.SlabH0.h0_le_one N hN hD
  have H := cvx_of N hD.ha2 hD.hb0
  have hq5 := g5_nonpos N hN hD hC ht1 h1 hg
  have hR : ¬ Region34N N := fun R => region34_false N hN hD.ha2 hD.hb0 hD.hOB ht1 h1 R
  unfold g5 at hq5
  unfold WallsN
  unfold Region34N at hR
  have hq : N.s ≠ 1 → -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) := fun h => by linarith [hq5 h]
  have hg' : N.h2 - 1 ≤ -N.a2 := by linarith
  have hQ0 : N.h0 < -N.a0 → N.b0 * N.h2 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 → -N.a0 * (1 - N.h2) = -N.a2 * (1 - N.h0) →
      N.s ≤ 1 → False := fun x1 x2 x3 x4 =>
    q0_false N hN hD.hOB hD.ha2 hD.hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ H h1 x1 (by linarith) x3 x4
  clear hq5 hg hN hD hC
  generalize -N.a0 = a, N.b0 = b, N.h0 = h, -N.a2 = c, -N.b2 = e, N.h2 = k, N.s = s, N.t = t at *
  refine ⟨hq, fun h' => ?_, fun hL hM hJ hq' => ?_, fun hJ => ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨hkh, hne⟩ := hc
    have q := mul_le_mul_of_nonneg_left (hq h') H.hk.le
    have i1 := mul_nonneg (sub_nonneg.2 (hkh.trans h1)) H.x0F4.le
    have i2 := mul_nonneg H.hc.le (sub_nonneg.2 hkh)
    have z1 : (1 - k) * (k * a - h * c) = 0 := by linarith
    have z2 : c * (h - k) = 0 := by linarith
    have k1 : k = 1 := by
      rcases mul_eq_zero.1 z1 with z | z
      · linarith
      · exact absurd z H.x0F4.ne'
    have k2 : h = k := by
      rcases mul_eq_zero.1 z2 with z | z
      · exact absurd z H.hc.ne'
      · linarith
    exact hne (k2.trans k1) k1
  · by_contra hs
    push Not at hs
    rcases hq'.lt_or_eq with hq' | hq'
    swap
    · exact hQ0 hL hM hq' hs
    refine hR ⟨hL, hM, hq', hJ, ?_⟩
    have i1 : 0 < a * e + b * (h * c - a * (k - 1)) := add_pos_of_pos_of_nonneg (mul_pos H.ha H.he) (mul_nonneg H.hb.le (sub_nonneg.2 hJ))
    have i2 := mul_nonneg (sub_nonneg.2 hs) i1.le
    have i3 := mul_pos (mul_pos (sub_pos.2 hL) H.ht) (sub_pos.2 hq')
    unfold D3
    linarith
  · exact le_of_mul_le_mul_right (hJ.trans (mul_le_mul_of_nonneg_left hg' H.ha.le)) H.hc

end geom

/-- The open statement `Edge23.StageGOpen29Q23` with one more hypothesis, the walls `WallsN`. -/
def StageGOpen29Q24 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → WallsN N → False

theorem stageGOpen29Q23_of_Q24 (hQ : StageGOpen29Q24) : Edge23.StageGOpen29Q23 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23
    (walls_of N hI hD hC ht ha)

end Minimality.H29.Chamber
