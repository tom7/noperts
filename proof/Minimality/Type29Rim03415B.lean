module

public import Minimality.Type29Rim03415

/-!
# Type 29: the total order on the rim 03415, second variant of `y0 < y3`

The same view and the same core as in `Type29Rim03415` (`w14_core`).  Here `1 < b + h`, and `y0 < y3` follows from three rows at three fixed views, with free weights `m1`, `m2`, `m3`:

* the row 3, 0 of the rim 0143 along the edge 05 (`x0 - x5`);
* the row 5, 3 of the rim 1235 at the common direction `(-a k, -h e, h k)` of the facets 015 and 124;
* the row 2, 1 of the rim 1235 at the common direction `(-a, b + h - 1, 0)` of the facets 035 and 1456.

The six conditions `g1` to `g6` are the signs of the coefficients of the Gram matrix of `x3 - x6`, `x4 - x6`, `x5 - x6` in what is left.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.Rim03415B
open Minimality.H29.Edge34 Minimality.H29.Rim0235 Minimality.H29.RimCerts12 Minimality.H29.Rim03415

/-- **Region W15**. -/
structure RegionW15 (a b h c e k s t w0 w1 w n1 m1 m2 m3 : ℝ) : Prop extends RegionBase a b h c e k s t w0 w1 w n1 where
  n0 : 1 < b + h
  c4 : k * b + h * e < k
  c6 : e * (a - h) < (1 + c - k) * (1 - b)
  c7 : s + t - 1 < (t * a + (s - 1) * b - t * h + t)
  d2 : 0 < a * k * (b * (1 - k) + e * (1 - h)) + h * e * (a * (1 - k) - c * (1 - h)) + h * k * (a * e + b * c)
  d6 : h < (k * a - h * c)
  d7 : (s - 1) * (h * e) + t * (h * k) < t * (a * k)
  d8 : s * (h * k) < (1 - t) * (a * k) + s * (h * e)
  d10 : 0 < a * (k * b + h * e) + (1 - b - h) * (k * a - h * c)
  d11 : 0 < a * (b * (1 - k) + e * (1 - h)) + (1 - b - h) * (a * (1 - k) - c * (1 - h))
  m1p : 0 ≤ m1
  m2p : 0 ≤ m2
  m3p : 0 ≤ m3
  g1 : m1 * ((1 - h) * h * (s + t - 1) ^ 2) - m2 * (h * k * (s + t - 1)) ≤ (1 - h) * (s + t - 1)
  g2 : ((1 - t) * a - s * b - s * h + s) * w < m1 * ((1 - t) * a - s * b - s * h + s) ^ 2 + m3 * ((s * k - (1 - t) * c - s * e) * ((1 - t) * a - s * b - s * h + s))
  g3 : 0 ≤ m1 * ((t * a + (s - 1) * b - t * h + t) * ((t * a + (s - 1) * b - t * h + t) - (s + t - 1))) - m2 * (h * (k * t - e) * (s - 1) + k * t * (a - h * s)) + m3 * ((t * (k - c) - (1 - s) * e) * (t * a - (s - 1) * (1 - b - h)))
  g4 : (1 - h) * (s + t - 1) * w - ((1 - t) * a - s * b - s * h + s) - m1 * ((s + t - 1) * ((1 - t) * a - s * b - s * h + s) * (1 - 2 * h)) + m2 * (k * (a - h * s) * (1 - t) - h * s * (k * t - e)) - m3 * (k * (s + t - 1) * ((1 - t) * a - s * b - s * h + s)) ≤ 0
  g5 : -(t * a + (s - 1) * b - t * h + t) - m1 * ((s + t - 1) * ((1 - h) * ((t * a + (s - 1) * b - t * h + t) - (s + t - 1)) - (t * a + (s - 1) * b - t * h + t) * h)) - m2 * (h * k * (s + t - 1) - (h * (k * t - e) * (s - 1) + k * t * (a - h * s))) - m3 * (k * (s + t - 1) * (t * a - (s - 1) * (1 - b - h))) ≤ 0
  g6 : -(t * a + (s - 1) * b - t * h + t) * w + m1 * (((1 - t) * a - s * b - s * h + s) * (2 * (t * a + (s - 1) * b - t * h + t) - (s + t - 1))) - m2 * (k * (a - h * s) * (1 - t) - h * s * (k * t - e)) + m3 * ((s * k - (1 - t) * c - s * e) * (t * a - (s - 1) * (1 - b - h)) + (t * (k - c) - (1 - s) * e) * ((1 - t) * a - s * b - s * h + s)) ≤ 0

section geom
variable {x : Fin 7 → ℝ³}

theorem w15_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t w0 w1 w n1 m1 m2 m3 : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (hg : k ≤ 1 + c)
    (hC : (0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫ ∧ ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0) ∨ (⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0))
    (R : RegionW15 a b h c e k s t w0 w1 w n1 m1 m2 m3) : False := by
  refine w14_core N hN hOB ha2 hb0 L H ht1 hC R.toRegionBase ?_
  obtain ⟨-, e30, -, yw⟩ := frame N L
  have wp := R.w0p.trans R.w0w
  have r3' := R.r3
  obtain ⟨-, n0, c4, c6, c7, d2, d6, d7, d8, d10, d11, m1p, m2p, m3p, g1, g2, g3, g4, g5, g6⟩ := R
  have hh := H.hh
  have hk0 := H.hk
  have he := H.he
  have ha : 0 < a := H.ha
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hal := H.x0F8
  have hZ := H.x0F4
  have hhk := mul_pos hh hk0
  have hah := mul_pos ha hh
  have hbt : 0 < (t * a - (s - 1) * (1 - b - h)) := (mul_pos_iff_of_pos_left wp).1 (hal.trans r3')
  have hH : 0 < k * b + h * e := add_pos (mul_pos hk0 H.hb) (mul_pos hh he)
  have t1 : 0 ≤ ⟪x 3 - x 0, Y N a (1 - b) (-h)⟫ := by
    have y2 := H.x5F2
    refine row_gen N hN ha2 hb0 L 0 (v := ![a, 1 - b, -h]) (d := ![-a, b + h, 0]) (fun i => ?_) 2
    fin_cases i
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
  have t2 : 0 ≤ ⟪x 5 - x 3, Y N (a * k) (h * e) (-(h * k))⟫ := by
    have y0 := mul_pos hH hZ
    have y3 := mul_pos ha (sub_pos.2 c4)
    have y6 := mul_pos he (sub_pos.2 d6)
    refine row_gen N hN ha2 hb0 L 1 (v := ![a * k, h * e, -(h * k)]) (d := ![1, -1, 0]) (fun i => ?_) 3
    fin_cases i
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
  have t3 : 0 ≤ ⟪x 2 - x 1, Y N a (1 - b - h) 0⟫ := by
    have y4 := mul_pos hk0 (sub_pos.2 n0)
    have y6 := mul_nonneg (show 0 ≤ 1 + c - k by linarith) (sub_pos.2 n0).le
    have y6' := mul_pos ha he
    refine row_gen N hN ha2 hb0 L 1 (v := ![a, 1 - b - h, 0]) (d := ![0, 0, -1]) (fun i => ?_) 0
    fin_cases i
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; ring
      · simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · right; constructor
      · refine le_of_eq ?_; simp [rimSgn, ffp]; try ring
      · simp [rimSgn, ffp]; try linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by simpa [rimCpt] using coord N L 2
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have e53 : x 5 - x 3 = (-1 : ℝ) • (x 3 - x 6) + (x 5 - x 6) := by module
  have e21 : (s + t - 1) • (x 2 - x 1) = (k * (s + t - 1)) • (x 3 - x 6) + (-(s * k - (1 - t) * c - s * e)) • (x 4 - x 6) + (-(t * (k - c) - (1 - s) * e)) • (x 5 - x 6) := by
    rw [h36, h46, h56, h2]; module
  have v1 : (s + t - 1) • Y N a (1 - b) (-h) = (h * (s + t - 1)) • (x 3 - x 6) + ((1 - t) * a - s * b - s * h + s) • (x 4 - x 6) + ((t * a + (s - 1) * b - t * h + t) - (s + t - 1)) • (x 5 - x 6) := by
    rw [h36, h46, h56]; unfold Y; module
  have v2 : (s + t - 1) • Y N (a * k) (h * e) (-(h * k)) = (h * k * (s + t - 1)) • (x 3 - x 6) + (k * (a - h * s) * (1 - t) - h * s * (k * t - e)) • (x 4 - x 6) + (h * (k * t - e) * (s - 1) + k * t * (a - h * s)) • (x 5 - x 6) := by
    rw [h36, h46, h56]; unfold Y; module
  have v3 : (s + t - 1) • Y N a (1 - b - h) 0 = ((1 - t) * a - s * b - s * h + s) • (x 4 - x 6) + (t * a - (s - 1) * (1 - b - h)) • (x 5 - x 6) := by
    rw [h46, h56]; unfold Y; module
  have q1 := mul_nonneg hsg.le (mul_nonneg hsg.le t1)
  have q2 := mul_nonneg hsg.le t2
  have q3 := mul_nonneg hsg.le (mul_nonneg hsg.le t3)
  rw [← real_inner_smul_right, ← real_inner_smul_left, v1, e30] at q1
  rw [← real_inner_smul_right, v2, e53] at q2
  rw [← real_inner_smul_right, ← real_inner_smul_left, v3, e21] at q3
  rw [yw, ← real_inner_smul_left, e30]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at q1 q2 q3 ⊢
  simp only [real_inner_comm (x 3 - x 6) (x 4 - x 6), real_inner_comm (x 3 - x 6) (x 5 - x 6), real_inner_comm (x 4 - x 6) (x 5 - x 6)] at q1 q2 q3 ⊢
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hUU : 0 ≤ ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_nonneg
  have hCC : 0 ≤ ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_nonneg
  generalize ⟪x 3 - x 6, x 4 - x 6⟫ = ub at *
  generalize ⟪x 3 - x 6, x 5 - x 6⟫ = uc at *
  generalize ⟪x 4 - x 6, x 5 - x 6⟫ = bc at *
  generalize ⟪x 3 - x 6, x 3 - x 6⟫ = uu at *
  generalize ⟪x 4 - x 6, x 4 - x 6⟫ = bb at *
  generalize ⟪x 5 - x 6, x 5 - x 6⟫ = cc at *
  clear t1 t2 t3 v1 v2 v3 e21 e53 e30 yw h6 h2 h36 h46 h56 hC H L c4 c6 c7 d2 d6 d7 d8 d10 d11 r3'
  generalize ((1 - t) * a - s * b - s * h + s) = F08 at *
  generalize (t * a + (s - 1) * b - t * h + t) = F7 at *
  generalize (t * a - (s - 1) * (1 - b - h)) = BT at *
  generalize (s * k - (1 - t) * c - s * e) = BE at *
  generalize (t * (k - c) - (1 - s) * e) = GA at *
  generalize (k * (a - h * s) * (1 - t) - h * s * (k * t - e)) = B2 at *
  generalize (h * (k * t - e) * (s - 1) + k * t * (a - h * s)) = C2 at *
  generalize s + t - 1 = S at *
  linarith [mul_nonneg m1p q1, mul_nonneg m2p q2, mul_nonneg m3p q3, mul_nonneg (sub_nonneg.2 g1) hUU, mul_pos (sub_pos.2 g2) hBB, mul_nonneg g3 hCC,
    mul_nonneg (neg_nonneg.2 g4) (neg_nonneg.2 hUB), mul_nonneg (neg_nonneg.2 g5) (neg_nonneg.2 hUC), mul_nonneg (neg_nonneg.2 g6) (neg_nonneg.2 hBC)]

/-- `RegionW15` for some ratios and weights, in the letters of the normal form. -/
def RegionW15N (N : NF29 x) : Prop := ∃ w0 w1 w n1 m1 m2 m3, RegionW15 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t w0 w1 w n1 m1 m2 m3

theorem regionW15_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (ht1 : N.t < 1) (hg : N.a2 + N.h2 ≤ 1) (R : RegionW15N N) : False := by
  obtain ⟨w0, w1, w, n1, m1, m2, m3, R⟩ := R
  have H := cvx_of N ha2 hb0
  have hL : N.h0 < -N.a0 := by
    have h2 := mul_nonneg H.hh.le (sub_nonneg.2 R.hs1)
    linarith [R.q1, mul_nonneg R.w1p.le h2]
  exact w15_false N hN hOB ha2 hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ H ht1 (by linarith)
    (cases34 N hN hOB hL (by linarith [R.hMH])) R

end geom

/-- The open statement `Rim03415.StageGOpen29Q21` with one more hypothesis, the negation of `RegionW15N`. -/
def StageGOpen29Q22 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ RegionW15N N → False

theorem stageGOpen29Q21_of_Q22 (hQ : StageGOpen29Q22) : Rim03415.StageGOpen29Q21 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14
    (fun R => regionW15_false N hI hD.ha2 hD.hb0 hD.hOB ht ha R)

end Minimality.H29.Rim03415B
