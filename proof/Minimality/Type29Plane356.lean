module

public import Minimality.Type29Edge56

/-!
# Type 29: two rows in the plane of the facet 356

Row B: the row 2, 1 of the rim 1235 along the edge 56, `0 ≤ S k ⟪U, C⟫ - be ⟪B, C⟫ - ga |C|²` (as in `Type29Edge56`).
Row A: the row 1, 5 of the rim 1435 at the common line of the facets 234 and 356, where the view is `P U + Y2 C`, `P = e s + g (1 - t)`, `Y2 = t g - (s - 1) e`, `g = 1 + c - k`:
`0 ≤ ⟪s B - (s - 1) C, P U + Y2 C⟫`.
`S k A + (s - 1) P B` has no `⟪U, C⟫`, and all that is left is `≤ 0`; the coefficient of `|C|²` is `-(s - 1) (Y2 (S k - P) + t P) < 0`, since `ga = t - Y2`.
Real conditions: the line 234/356 lies in the cone of 1435 (`A1`, `A4`) and the coefficient of `⟪B, C⟫` has the right sign (`D`).  The other cone conditions are products of convexity inequalities.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.Plane356
open Minimality.H29.Edge34

/-- **Region W10.** -/
structure RegionW10 (a b h c e k s t : ℝ) : Prop where
  hs1 : 1 < s
  hu1 : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hq : a * (1 - k) - c * (1 - h) < 0
  A1 : a * (e * s + (1 + c - k) * (1 - t)) < h * (s * ((1 + c - k) + e))
  A4 : e * s + (1 + c - k) * (1 - t) < k * (s + t - 1)
  D : (s - 1) * (e * s + (1 + c - k) * (1 - t)) * (s * k - (1 - t) * c - s * e) ≤ s * (s + t - 1) * k * (t * (1 + c - k) - (s - 1) * e)

section geom
variable {x : Fin 7 → ℝ³}

theorem w10_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hg : k ≤ 1 + c)
    (R : RegionW10 a b h c e k s t) : False := by
  obtain ⟨hs1, hu1, hq, A1, A4, D⟩ := R
  have ha := H.ha
  have he := H.he
  have hh := H.hh
  have hs := H.hs
  have ht := H.ht
  have hk0 := H.hk
  have ht0 : 0 < 1 - t := sub_pos.2 ht1
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hg0 : 0 ≤ 1 + c - k := by linarith
  have hY2 := H.x2F7
  have hP : 0 < e * s + (1 + c - k) * (1 - t) := add_pos_of_pos_of_nonneg (mul_pos he hs) (mul_nonneg hg0 ht0.le)
  -- row B
  have r21 : 0 ≤ ⟪x 2 - x 1, Y N s (t - 1) 0⟫ := by
    have q1 := mul_pos hh hs
    have q2 := F8_aux H ht1 h1 hq
    have q4 := mul_pos ht0 hk0
    have q6 := mul_pos hs he
    have q6' := mul_nonneg ht0.le hg0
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
  -- row A
  have r15 : 0 ≤ ⟪x 1 - x 5, Y N (s * ((1 + c - k) + e)) (e * (s + t - 1)) (-(e * s + (1 + c - k) * (1 - t)))⟫ := by
    have E1 := sub_pos.2 A1
    have kr : 0 < k * (s * ((1 + c - k) + e)) - c * (e * s + (1 + c - k) * (1 - t)) := by
      have p1 := mul_pos hk0 E1
      have p2 := mul_pos H.x0F4 hP
      have p3 : 0 < h * (k * (s * ((1 + c - k) + e)) - c * (e * s + (1 + c - k) * (1 - t))) := by linarith
      exact (mul_pos_iff_of_pos_left hh).1 p3
    have q0 := mul_pos H.hb kr
    have q0' := mul_pos he E1
    have q0'' := mul_pos H.x0F4 (mul_pos he hsg)
    have q2 := mul_pos H.x2F8 H.x4F2
    have q3 := mul_pos (by linarith : 0 < (1 + c - k) + e) H.x0F8
    have q4 := mul_pos he (sub_pos.2 A4)
    have q7 := mul_pos hsg hY2
    refine row_gen N hN ha2 hb0 L 2 (v := ![s * ((1 + c - k) + e), e * (s + t - 1), -(e * s + (1 + c - k) * (1 - t))]) (d := ![0, 2, -1]) (fun i => ?_) 1
    fin_cases i
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; linarith
  -- the frame
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by simpa [rimCpt] using coord N L 2
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have v15 : (s + t - 1) • (x 1 - x 5) = s • (x 4 - x 6) + (1 - s) • (x 5 - x 6) := by
    rw [h46, h56, show x 1 - x 5 = -(x 5 - x 1) by abel]; module
  have v21 : (s + t - 1) • (x 2 - x 1) = ((s + t - 1) * k) • (x 3 - x 6) + (-(s * k - (1 - t) * c - s * e)) • (x 4 - x 6) +
      (-(t * (k - c) - (1 - s) * e)) • (x 5 - x 6) := by
    rw [h36, h46, h56, h2]; module
  have y1 : Y N s (t - 1) 0 = x 5 - x 6 := by rw [h56]; unfold Y; module
  have y2 : Y N (s * ((1 + c - k) + e)) (e * (s + t - 1)) (-(e * s + (1 + c - k) * (1 - t))) =
      (e * s + (1 + c - k) * (1 - t)) • (x 3 - x 6) + (t * (1 + c - k) - (s - 1) * e) • (x 5 - x 6) := by rw [h36, h56]; unfold Y; module
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hCC : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have pB := mul_nonneg hsg.le r21
  rw [← real_inner_smul_left, v21, y1, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left] at pB
  have pA := mul_nonneg hsg.le r15
  rw [← real_inner_smul_left, v15, y2] at pA
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at pA
  rw [real_inner_comm (x 3 - x 6) (x 4 - x 6), real_inner_comm (x 3 - x 6) (x 5 - x 6)] at pA
  generalize ⟪x 3 - x 6, x 4 - x 6⟫ = UB at *
  generalize ⟪x 3 - x 6, x 5 - x 6⟫ = UC at *
  generalize ⟪x 4 - x 6, x 5 - x 6⟫ = BC at *
  generalize ⟪x 5 - x 6, x 5 - x 6⟫ = CC at *
  have hs1' := sub_pos.2 hs1
  have t1 := mul_nonneg (mul_pos hsg hk0).le pA
  have t2 := mul_nonneg (mul_pos hs1' hP).le pB
  have t3 := mul_nonneg (mul_pos (mul_pos hsg hk0) (mul_pos hs hP)).le (neg_nonneg.2 hUB)
  have t4 := mul_nonneg (sub_nonneg.2 D) (neg_nonneg.2 hBC)
  have t5 := mul_pos (mul_pos hs1' (add_pos (mul_pos hY2 (sub_pos.2 A4)) (mul_pos ht hP))) hCC
  linarith

/-- `RegionW10` in the letters of the normal form. -/
def RegionW10N (N : NF29 x) : Prop := RegionW10 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionW10_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (ht1 : N.t < 1) (h1 : N.h0 ≤ 1) (hg : N.a2 + N.h2 ≤ 1) (R : RegionW10N N) : False :=
  w10_false N hN hOB ha2 hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N ha2 hb0) ht1 h1 (by linarith) R

end geom

/-- The open statement `Edge56.StageGOpen29Q15` with one more hypothesis, the negation of `RegionW10N`. -/
def StageGOpen29Q16 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ RegionW10N N → False

theorem stageGOpen29Q15_of_Q16 (hQ : StageGOpen29Q16) : Edge56.StageGOpen29Q15 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56
    (fun R => regionW10_false N hI hD.ha2 hD.hb0 hD.hOB ht (Minimality.SlabH0.h0_le_one N hI hD) ha R)

end Minimality.H29.Plane356
