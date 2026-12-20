module

public import Minimality.Type29Rim03415B

/-!
# Type 29: a wall for `h c ≤ a (k - 1)`, from the edge 23

Put `P = x3 - x4 = U - B` with `U = x3 - x6`, `B = x4 - x6`, `C = x5 - x6`.  For `h c ≤ a (k - 1)` case B at the edge 34 is impossible (`caseB_false23`), because the view along the edge 23 is in the cone of the rim 0143.
The same row, `0 ≤ ⟪x2 - x3, P⟫`, settles case A (`⟪x0 - x5, P⟫ ≤ 0 ≤ ⟪C, P⟫`) as soon as `x0 - x5` is a positive multiple of `x2 - x3`, plus `U`, plus `C`, with weights of the right sign:
`F28 S (x0 - x5) - F08 S (x2 - x3) = S (h F28 - (k - 1) F08) U + ((f07 - S) F28 - Y2 F08) C`, where `S = s + t - 1`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.Edge23
open Minimality.H29.Edge34 Minimality.H29.Rim0235 Minimality.H29.RimCerts12 Minimality.H29.Rim03415

/-- **Wall J23.** -/
structure WallJ23 (a b h c e k s t : ℝ) : Prop where
  hJ : h * c ≤ a * (k - 1)
  hL : h < a
  hMH : k * b + h * e < a * e + b * c
  g1 : (k - 1) * ((1 - t) * a - s * b - s * h + s) < h * ((1 - t) * c + s * e - s * k + s)
  g2 : (t * (1 + c - k) - (s - 1) * e) * ((1 - t) * a - s * b - s * h + s) ≤ ((t * a + (s - 1) * b - t * h + t) - (s + t - 1)) * ((1 - t) * c + s * e - s * k + s)

section geom
variable {x : Fin 7 → ℝ³}

theorem caseA_false23 (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : WallJ23 a b h c e k s t)
    (hC : 0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫) (h05 : ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0) : False := by
  obtain ⟨hJ, -, -, g1, g2⟩ := R
  have hk1 : 1 < k := by
    by_contra hk
    push Not at hk
    nlinarith [mul_pos H.hh H.hc, mul_nonneg H.ha.le (sub_nonneg.2 hk)]
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have r := row34 N hN ha2 hb0 L H (v0 := c) (v1 := e) (v2 := 1 - k) (by simp [ffp]; nlinarith) (by simp [ffp]; nlinarith)
    (by simp [ffp]; nlinarith) (by simp [ffp]; nlinarith [H.x2F3]) (by simp [ffp]; nlinarith [H.he]) (by simp [ffp]; linarith)
    (by simp [ffp]; nlinarith) (by simp [ffp]; nlinarith [H.x2F7]) (by simp [ffp]; nlinarith [H.x2F8])
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have h28 := H.x2F8
  have h08 := H.x0F8
  obtain ⟨e05, -, -, -⟩ := frame N L
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have e23 : (s + t - 1) • Y N c e (1 - k) = ((s + t - 1) * (k - 1)) • (x 3 - x 6) + ((1 - t) * c + s * e - s * k + s) • (x 4 - x 6) + (t * (1 + c - k) - (s - 1) * e) • (x 5 - x 6) := by
    rw [h36, h46, h56]; unfold Y; module
  have e34 : x 3 - x 4 = (x 3 - x 6) + (-1 : ℝ) • (x 4 - x 6) := by module
  have q1 := mul_nonpos_of_nonneg_of_nonpos hsg.le h05
  rw [← real_inner_smul_left, e05, e34] at q1
  have q2 : 0 ≤ (s + t - 1) * ⟪Y N c e (1 - k), x 3 - x 4⟫ := mul_nonneg hsg.le (by rw [real_inner_comm]; exact r)
  rw [← real_inner_smul_left, e23, e34] at q2
  rw [e34] at hC
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at q1 q2 hC
  simp only [real_inner_comm (x 3 - x 6) (x 4 - x 6), real_inner_comm (x 3 - x 6) (x 5 - x 6), real_inner_comm (x 4 - x 6) (x 5 - x 6)] at q1 q2 hC
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hUU : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  generalize ⟪x 3 - x 6, x 4 - x 6⟫ = ub at *
  generalize ⟪x 3 - x 6, x 5 - x 6⟫ = uc at *
  generalize ⟪x 4 - x 6, x 5 - x 6⟫ = bc at *
  generalize ⟪x 3 - x 6, x 3 - x 6⟫ = uu at *
  generalize ⟪x 4 - x 6, x 4 - x 6⟫ = bb at *
  clear e23 e34 e05 h6 h36 h46 h56 r h05 H L hJ hk1 hM
  generalize ((1 - t) * a - s * b - s * h + s) = F08 at *
  generalize ((1 - t) * c + s * e - s * k + s) = F28 at *
  generalize (t * a + (s - 1) * b - t * h + t) = F7 at *
  generalize (t * (1 + c - k) - (s - 1) * e) = Y2 at *
  generalize s + t - 1 = S at *
  linarith [mul_nonneg h08.le q2, mul_nonpos_of_nonneg_of_nonpos h28.le q1, mul_pos (mul_pos hsg (sub_pos.2 g1)) (show 0 < uu - ub by linarith), mul_nonneg (sub_nonneg.2 g2) (show 0 ≤ uc - bc by linarith)]

/-- `WallJ23` in the letters of the normal form. -/
def WallJ23N (N : NF29 x) : Prop := WallJ23 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem wallJ23_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x) (h1 : N.h0 ≤ 1) (R : WallJ23N N) : False := by
  have H := cvx_of N ha2 hb0
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases cases34 N hN hOB R.hL (by linarith [R.hMH]) with ⟨hC, h05⟩ | ⟨hC, h20⟩
  · exact caseA_false23 N hN ha2 hb0 hOB L H R hC h05
  · exact caseB_false23 N hN ha2 hb0 hOB L H h1 R.hJ hC h20

end geom

/-- The open statement `Rim03415B.StageGOpen29Q22` with one more hypothesis, the negation of `WallJ23N`. -/
def StageGOpen29Q23 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ WallJ23N N → False

theorem stageGOpen29Q22_of_Q23 (hQ : StageGOpen29Q23) : Rim03415B.StageGOpen29Q22 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15
    (fun R => wallJ23_false N hI hD.ha2 hD.hb0 hD.hOB (Minimality.SlabH0.h0_le_one N hI hD) R)

end Minimality.H29.Edge23
