module

public import Minimality.Type29RimH

/-!
# Type 29: the edge 36

Along the edge 36 the row 1, 4 of the rim 1435 is `0 ≤ (1 - t) ⟪U, B⟫ + t ⟪U, C⟫` with `U = x3 - x6`, `B = x4 - x6`, `C = x5 - x6`.
Both products are `≤ 0` (`OB6`), so both vanish; then the row 1, 5 at a view next to it (towards the edge 56) is `0 ≤ s ⟪B, C⟫ - (s - 1) |C|²`, which is false for `1 < s`.
The edge 36 lies in the cone of 1435 as soon as `a < h s` and `e < t k`; the other conditions are convexity.
So `1 < s`, `a < h s`, `e < t k` never hold together: no other hypothesis on the shape.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.Edge36
open Minimality.H29.Edge34

/-- Finitely many strict inequalities survive a small step. -/
theorem small_step {f0 f1 f2 f3 f4 f6 : ℝ} (g0 g1 g2 g3 g4 g6 : ℝ) (h0 : 0 < f0) (h1 : 0 < f1) (h2 : 0 < f2) (h3 : 0 < f3) (h4 : 0 < f4) (h6 : 0 < f6) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < f0 + δ * g0 ∧ 0 < f1 + δ * g1 ∧ 0 < f2 + δ * g2 ∧ 0 < f3 + δ * g3 ∧ 0 < f4 + δ * g4 ∧ 0 < f6 + δ * g6 := by
  have key : ∀ {f : ℝ} (g : ℝ), 0 < f → ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < f + δ * g := by
    intro f g hf
    have hc := (show Continuous (fun δ : ℝ => f + δ * g) by fun_prop).tendsto 0
    simp only [zero_mul, add_zero] at hc
    exact (hc.eventually (lt_mem_nhds hf)).filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < δ := eventually_mem_nhdsWithin
  obtain ⟨δ, h⟩ := (hp.and ((key g0 h0).and ((key g1 h1).and ((key g2 h2).and ((key g3 h3).and ((key g4 h4).and (key g6 h6))))))).exists
  exact ⟨δ, h⟩

section geom
variable {x : Fin 7 → ℝ³}

/-- **The edge 36**: `1 < s`, `a < h s`, `e < t k` never hold together.  `T` is convexity (`x6` against the facet 023). -/
theorem edge36_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1)
    (T : 0 < s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c))
    (hs1 : 1 < s) (hsa : a < h * s) (hte : e < t * k) : False := by
  have hh := H.hh
  have hs := H.hs
  have ht := H.ht
  have hk0 := H.hk
  have he := H.he
  have ht0 : 0 < 1 - t := sub_pos.2 ht1
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hks : 0 < k * s - c := by
    have p1 := mul_pos hk0 (sub_pos.2 hsa)
    have p2 : 0 < h * (k * s - c) := by linarith [H.x0F4]
    exact (mul_pos_iff_of_pos_left hh).1 p2
  have E0 : 0 < s * (k * b + h * e) + t * (k * a - h * c) - (a * e + b * c) := by
    linarith [mul_pos he (sub_pos.2 hsa), mul_pos H.hb hks, mul_pos ht H.x0F4]
  have E1 := sub_pos.2 hsa
  have E4 := sub_pos.2 hte
  -- the view along the edge 36
  have r14 : 0 ≤ ⟪x 1 - x 4, Y N s t (-1)⟫ := by
    refine row_gen N hN ha2 hb0 L 2 (v := ![s, t, -1]) (d := ![0, 0, 1]) (fun i => ?_) 0
    fin_cases i
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith [H.x0F8]
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]
    · left; simp [rimSgn, ffp]; linarith [H.x2F7]
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; exact ht
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; exact hs
  -- a view next to it
  obtain ⟨δ, hδ, d0, d1, d2, d3, d4, d6⟩ := small_step (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) (h * s)
    (s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h))) ((1 - t) * a - s * b - s * h + s) (-((1 - t) * k))
    (-(e * s) - (1 - t) * (1 + c - k)) E0 E1 T H.x0F8 E4 H.x2F7
  have r15 : 0 ≤ ⟪x 1 - x 5, Y N (s + δ * s) (t + δ * (t - 1)) (-1)⟫ := by
    have q7 := mul_pos hδ hsg
    refine row_gen N hN ha2 hb0 L 2 (v := ![s + δ * s, t + δ * (t - 1), -1]) (d := ![0, 0, 1]) (fun i => ?_) 1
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
      · simp [rimSgn, ffp]; exact hs
  -- the frame
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have v14 : (s + t - 1) • (x 1 - x 4) = (1 - t) • (x 4 - x 6) + t • (x 5 - x 6) := by
    rw [h46, h56, show x 1 - x 4 = -(x 4 - x 1) by abel]; module
  have v15 : (s + t - 1) • (x 1 - x 5) = s • (x 4 - x 6) + (1 - s) • (x 5 - x 6) := by
    rw [h46, h56, show x 1 - x 5 = -(x 5 - x 1) by abel]; module
  have y1 : Y N s t (-1) = x 3 - x 6 := by rw [h36]; unfold Y; module
  have y2 : Y N (s + δ * s) (t + δ * (t - 1)) (-1) = (x 3 - x 6) + δ • (x 5 - x 6) := by rw [h36, h56]; unfold Y; module
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hCC : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have p1 := mul_nonneg hsg.le r14
  rw [← real_inner_smul_left, v14, y1, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (x 3 - x 6) (x 4 - x 6),
    real_inner_comm (x 3 - x 6) (x 5 - x 6)] at p1
  have a1 := mul_nonneg ht0.le (neg_nonneg.2 hUB)
  have a2 := mul_nonneg ht.le (neg_nonneg.2 hUC)
  have zB : ⟪x 3 - x 6, x 4 - x 6⟫ = 0 := by
    have : (1 - t) * ⟪x 3 - x 6, x 4 - x 6⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left ht0.ne'
  have zC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0 := by
    have : t * ⟪x 3 - x 6, x 5 - x 6⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left ht.ne'
  have p2 := mul_nonneg hsg.le r15
  rw [← real_inner_smul_left, v15, y2] at p2
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at p2
  rw [real_inner_comm (x 3 - x 6) (x 4 - x 6), real_inner_comm (x 3 - x 6) (x 5 - x 6), zB, zC] at p2
  have b1 := mul_nonneg hδ.le (mul_nonneg hs.le (neg_nonneg.2 hBC))
  have b2 := mul_pos hδ (mul_pos (sub_pos.2 hs1) hCC)
  linarith

/-- The wall `Edge36N`: for `1 < s`, the edge 36 is not in the cone of 1435. -/
def Edge36N (N : NF29 x) : Prop := 1 < N.s → -N.a0 < N.h0 * N.s → N.t * N.h2 ≤ -N.b2

theorem edge36N_of (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x) (ht1 : N.t < 1) : Edge36N N := by
  intro hs1 hsa
  by_contra hcon
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have i1 := inside N L (i := 2) (j := 3) (p := 6) (by decide) (by decide)
  simp [ffp, rimCpt] at i1
  exact edge36_false N hN hOB ha2 hb0 L (cvx_of N ha2 hb0) ht1 (by linarith) hs1 hsa (not_le.1 hcon)

end geom

/-- The open statement `RimH.StageGOpen29Q13` with one more hypothesis, the wall `Edge36N`. -/
def StageGOpen29Q14 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36N N → False

theorem stageGOpen29Q13_of_Q14 (hQ : StageGOpen29Q14) : RimH.StageGOpen29Q13 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9
    (edge36N_of N hI hD.ha2 hD.hb0 hD.hOB ht)

end Minimality.H29.Edge36
