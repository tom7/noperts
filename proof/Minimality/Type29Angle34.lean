module

public import Minimality.Type29RimG

/-!
# Type 29: the rim 02465 along the edge 34

For `h c ≤ a (k - 1)`, `h < a` and `k b + h e < a e + b c` the view along the edge 34 sees the rim 02465, and only the case A of the exchange is left.
With `z i = ⟪x i, x3 - x4⟫`: `z4 < z6` from `OB6`, and `z6 ≤ z5`, `z0 ≤ z5`, `z0 ≤ z2` from case A.  If also `z2 < z4`, then the depths along the rim have one maximum and one minimum.  So `z4 ≤ z2`: the angle at `x4` in the triangle `x2 x3 x4` is not obtuse.
No region: the hypotheses are three simple inequalities.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.Angle34
open Minimality.H29.Edge34

section geom
variable {x : Fin 7 → ℝ³}

theorem angle34 (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (h1 : N.h0 ≤ 1) (hL : N.h0 < -N.a0) (hM : N.h2 * N.b0 - N.h0 * N.b2 < N.a0 * N.b2 - N.a2 * N.b0)
    (hJ : N.h0 * (-N.a2) ≤ (-N.a0) * (N.h2 - 1)) :
    0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫ ∧ ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 0 - x 2, x 3 - x 4⟫ ≤ 0 ∧ 0 ≤ ⟪x 2 - x 4, x 3 - x 4⟫ := by
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have H := cvx_of N ha2 hb0
  obtain ⟨A1, A2, A3⟩ : 0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫ ∧ ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 0 - x 2, x 3 - x 4⟫ ≤ 0 := by
    rcases PRows.exchange2 N hN hOB hL hM with hA | ⟨hC, h20, -⟩
    · exact hA
    · exact (caseB_false23 N hN ha2 hb0 hOB L H h1 hJ hC h20).elim
  refine ⟨A1, A2, A3, ?_⟩
  have o46 := (Exchange.depth_OB N hOB).2
  have hm := RimV.modesV N hN L (v := ![-1, 0, 1]) (d := ![1, 0, 0]) (fun i => by
    have p2 := H.x4F2
    have p3 := N.t345_0
    have p4 := H.he
    have p5 := H.hst
    have p6 := H.ht
    fin_cases i
    · left; simp [RimV.upV, ffp]; linarith
    · left; simp [RimV.upV, ffp]; linarith
    · left; simp [RimV.upV, ffp] at p2 ⊢; linarith
    · left; simp [RimV.upV, ffp]; linarith
    · left; simp [RimV.upV, ffp] at p4 ⊢; linarith
    · left; simp [RimV.upV, ffp]
    · right; constructor
      · simp [RimV.upV, ffp]
      · simp [RimV.upV, ffp] at p4 ⊢; linarith
    · right; constructor
      · simp [RimV.upV, ffp]
      · simp [RimV.upV, ffp]; linarith
    · left; simp [RimV.upV, ffp]; linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hm
  have Yb : Y N (-1) 0 1 = -(x 3 - x 4) := by simp only [Y]; module
  rw [Yb] at hm
  simp only [inner_neg_right] at hm
  rw [inner_sub_left] at A1 A2 A3 ⊢
  rcases hm with hm | hm | ⟨hm, hm'⟩ <;> linarith

/-- The wall of `angle34`, with the rows of case A. -/
def Angle34N (x : Fin 7 → ℝ³) (N : NF29 x) : Prop :=
  N.h0 < -N.a0 → N.h2 * N.b0 - N.h0 * N.b2 < N.a0 * N.b2 - N.a2 * N.b0 → N.h0 * (-N.a2) ≤ (-N.a0) * (N.h2 - 1) →
    0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫ ∧ ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 0 - x 2, x 3 - x 4⟫ ≤ 0 ∧ 0 ≤ ⟪x 2 - x 4, x 3 - x 4⟫

theorem angle34N_of (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x) (h1 : N.h0 ≤ 1) :
    Angle34N x N := fun hL hM hJ => angle34 N hN ha2 hb0 hOB h1 hL hM hJ

end geom

/-- The open statement `RimG.StageGOpen29Q11` with one more hypothesis, the wall `Angle34N`. -/
def StageGOpen29Q12 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34N x N → False

theorem stageGOpen29Q11_of_Q12 (hQ : StageGOpen29Q12) : RimG.StageGOpen29Q11 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8
    (angle34N_of N hI hD.ha2 hD.hb0 hD.hOB (Minimality.SlabH0.h0_le_one N hI hD))

end Minimality.H29.Angle34
