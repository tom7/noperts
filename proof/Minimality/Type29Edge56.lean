module

public import Minimality.Type29Edge36

/-!
# Type 29: the edge 56, one row

Along the edge 56 the row 2, 1 of the rim 1235 is `0 ≤ S k ⟪U, C⟫ - be ⟪B, C⟫ - ga |C|²` with `S = s + t - 1`, `be = s k - (1 - t) c - s e`, `ga = t (k - c) - (1 - s) e`
(`U = x3 - x6`, `B = x4 - x6`, `C = x5 - x6`).  For `be ≤ 0 < ga` every term is `≤ 0` and the last one is `< 0`.
The cone of 1235 needs `0 < s (k b + h e) - (1 - t) (k a - h c)` and `a (1 - k) < c (1 - h)`; the rest is convexity.
With the edge 36 (`Type29Edge36`) these are the only rows that contradict `OB6` alone on the sampled open shapes.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.Edge56
open Minimality.H29.Edge34

section geom
variable {x : Fin 7 → ℝ³}

/-- **The edge 56**: `be ≤ 0 < ga` is impossible when the edge 56 lies in the cone of 1235. -/
theorem edge56_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hg : k ≤ 1 + c)
    (hu1 : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)) (hq : a * (1 - k) - c * (1 - h) < 0)
    (hbe : s * k - (1 - t) * c - s * e ≤ 0) (hga : 0 < t * (k - c) - (1 - s) * e) : False := by
  have hs := H.hs
  have hk0 := H.hk
  have ht0 : 0 < 1 - t := sub_pos.2 ht1
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have r21 : 0 ≤ ⟪x 2 - x 1, Y N s (t - 1) 0⟫ := by
    have q1 := mul_pos H.hh hs
    have q2 := F8_aux H ht1 h1 hq
    have q4 := mul_pos ht0 hk0
    have q6 := mul_pos hs H.he
    have q6' := mul_nonneg ht0.le (by linarith : 0 ≤ 1 + c - k)
    refine row_gen N hN ha2 hb0 L 1 (v := ![s, t - 1, 0]) (d := ![0, 2, -1]) (fun i => ?_) 0
    fin_cases i
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith [H.x0F8]
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor <;> simp [rimSgn, ffp]
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; linarith
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by simpa [rimCpt] using coord N L 2
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have v21 : (s + t - 1) • (x 2 - x 1) = ((s + t - 1) * k) • (x 3 - x 6) + (-(s * k - (1 - t) * c - s * e)) • (x 4 - x 6) +
      (-(t * (k - c) - (1 - s) * e)) • (x 5 - x 6) := by
    rw [h36, h46, h56, h2]; module
  have y1 : Y N s (t - 1) 0 = x 5 - x 6 := by rw [h56]; unfold Y; module
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hCC : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have p := mul_nonneg hsg.le r21
  rw [← real_inner_smul_left, v21, y1, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left] at p
  linarith [mul_nonneg (mul_pos hsg hk0).le (neg_nonneg.2 hUC), mul_nonneg (neg_nonneg.2 hbe) (neg_nonneg.2 hBC), mul_pos hga hCC]

/-- The wall `Edge56N`, in the letters of the normal form (`a = -a0`, `c = -a2`, `e = -b2`). -/
def Edge56N (N : NF29 x) : Prop :=
  0 < N.s * (N.h2 * N.b0 + N.h0 * -N.b2) - (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
    N.s * N.h2 - (1 - N.t) * -N.a2 - N.s * -N.b2 ≤ 0 → N.t * (N.h2 - -N.a2) - (1 - N.s) * -N.b2 ≤ 0

theorem edge56N_of (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x) (ht1 : N.t < 1) (h1 : N.h0 ≤ 1)
    (hg : N.a2 + N.h2 ≤ 1) : Edge56N N := by
  intro hu1 hq hbe
  by_contra hga
  exact edge56_false N hN hOB ha2 hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N ha2 hb0) ht1 h1 (by linarith) hu1 hq hbe (not_le.1 hga)

end geom

/-- The open statement `Edge36.StageGOpen29Q14` with one more hypothesis, the wall `Edge56N`. -/
def StageGOpen29Q15 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56N N → False

theorem stageGOpen29Q14_of_Q15 (hQ : StageGOpen29Q15) : Edge36.StageGOpen29Q14 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36
    (edge56N_of N hI hD.ha2 hD.hb0 hD.hOB ht (Minimality.SlabH0.h0_le_one N hI hD) ha)

end Minimality.H29.Edge56
