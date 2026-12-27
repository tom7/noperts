module

public import Minimality.FaceTieBridge
public import Minimality.ResidueRows
public import Minimality.FaceCircleClosed
public import Minimality.SeamInstances
public import Minimality.SeamRouteFrame
public import Minimality.MidG0SeamS
public import Minimality.K02General
public import Minimality.SeamRouteLits
public import Minimality.SeamRowC05264
public import MathlibSubset
public import Minimality.SeamCovers
public import Minimality.Type24A1Tie
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MeasureTheory

namespace Minimality.SeamT1Pos
open Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.EdgeTieBridge
  Minimality.FaceTieBridge

variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

/-- First-order parallel-pair test along the tilt `d`: for each `j ≠ c` either the product of the
`u`-values is negative, or the `u`-value of `j` vanishes and the first-order term of `j` has the
sign opposite to `g_c`. -/
def ParPairFO {k : ℕ} (p : ZMod k → ℝ³) (u d : ℝ³) (a c : ZMod k) : Prop :=
  ∀ j, j ≠ c →
    (det3 (p (a + 1) - p a) (p j - p c) u * det3 (p (a + 1) - p a) (p c - p a) u < 0) ∨
    (det3 (p (a + 1) - p a) (p j - p c) u = 0 ∧
      det3 (p (a + 1) - p a) (p j - p c) d * det3 (p (a + 1) - p a) (p c - p a) u < 0)

theorem parPairFO_of_parPairAt {k : ℕ} {p : ZMod k → ℝ³} {u : ℝ³} {a c : ZMod k}
    (h : ParPairAt p u a c) (d : ℝ³) : ParPairFO p u d a c :=
  fun j hj => Or.inl (h j hj)

private theorem isOpen_parPairFO {k : ℕ} [NeZero k] (p : ZMod k → ℝ³) (u : ℝ³) (a c : ZMod k) :
    IsOpen {d : ℝ³ | ParPairFO p u d a c} := by
  have : {d : ℝ³ | ParPairFO p u d a c} = ⋂ j : ZMod k, {d : ℝ³ | j ≠ c →
      ((det3 (p (a + 1) - p a) (p j - p c) u * det3 (p (a + 1) - p a) (p c - p a) u < 0) ∨
      (det3 (p (a + 1) - p a) (p j - p c) u = 0 ∧
        det3 (p (a + 1) - p a) (p j - p c) d * det3 (p (a + 1) - p a) (p c - p a) u < 0))} := by
    ext d; simp [ParPairFO]
  rw [this]
  refine isOpen_iInter_of_finite fun j => ?_
  by_cases hj : j = c
  · simp [hj]
  by_cases q : det3 (p (a + 1) - p a) (p j - p c) u * det3 (p (a + 1) - p a) (p c - p a) u < 0
  · simp [hj, q]
  by_cases r : det3 (p (a + 1) - p a) (p j - p c) u = 0
  · simp only [hj, r, ne_eq, not_false_eq_true, true_and, false_or, forall_const, zero_mul, lt_self_iff_false]
    have hc : Continuous fun d : ℝ³ => det3 (p (a + 1) - p a) (p j - p c) d *
        det3 (p (a + 1) - p a) (p c - p a) u := by
      simp only [det3]; fun_prop
    exact isOpen_lt hc continuous_const
  · simp [hj, q, r]

private theorem ev_parPairFO {k : ℕ} [NeZero k] {p : ZMod k → ℝ³} {u d : ℝ³} {a c : ZMod k}
    (h : ParPairFO p u d a c) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ParPairAt p (u + ε • d) a c := by
  refine Filter.eventually_all.2 fun j => ?_
  by_cases hj : j = c
  · exact Filter.Eventually.of_forall fun _ h => absurd hj h
  rcases h j hj with h1 | ⟨h1, h2⟩
  · have hc : ContinuousAt (fun ε : ℝ =>
        det3 (p (a + 1) - p a) (p j - p c) (u + ε • d) *
          det3 (p (a + 1) - p a) (p c - p a) (u + ε • d)) 0 := by
      simp only [det3_add_smul]; fun_prop
    have := hc.eventually_lt (continuousAt_const (y := (0 : ℝ))) (by simpa [det3_add_smul] using h1)
    exact (this.filter_mono nhdsWithin_le_nhds).mono fun ε hε _ => hε
  · have hc : ContinuousAt (fun ε : ℝ =>
        det3 (p (a + 1) - p a) (p j - p c) d *
          (det3 (p (a + 1) - p a) (p c - p a) u + ε * det3 (p (a + 1) - p a) (p c - p a) d)) 0 := by
      fun_prop
    have := hc.eventually_lt (continuousAt_const (y := (0 : ℝ))) (by simpa using h2)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε hpos _
    have hpos' : (0 : ℝ) < ε := hpos
    simp only [det3_add_smul, h1, zero_add]
    nlinarith [mul_neg_of_pos_of_neg hpos' hε]

theorem hasInwardMotion_edgeOn_closedTie' (F : S0xFac m S x) (hx : Function.Injective x) {u : ℝ³}
    (Zu Zd : Finset (Fin m)) (hZu : ∀ t ∈ Zu, ⟪F.N t, u⟫ = 0) (hZd : ∀ t ∈ Zd, ⟪F.N t, u⟫ = 0)
    (d₀ : ℝ³) (hd₀Z : (∀ t ∈ Zu, 0 < ⟪F.N t, d₀⟫) ∧ ∀ t ∈ Zd, ⟪F.N t, d₀⟫ < 0)
    (T : Set (EdgeInst m n S)) (hT : T.Finite)
    (hcyc : ∀ I ∈ T, S0xCycUD S I.c I.U I.Dn)
    (hU : ∀ I ∈ T, ∀ t ∈ I.U, t ∈ Zu ∨ 0 < ⟪F.N t, u⟫)
    (hD : ∀ I ∈ T, ∀ t ∈ I.Dn, t ∈ Zd ∨ ⟪F.N t, u⟫ < 0)
    (hpp' : ∀ I ∈ T, ParPairFO (fun i => x (I.c i)) u d₀ I.a I.b)
    (hcov : ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b) :
    HasInwardMotion (univ.image x) := by
  set O : Set ℝ³ := {d | ((∀ t ∈ Zu, 0 < ⟪F.N t, d⟫) ∧ ∀ t ∈ Zd, ⟪F.N t, d⟫ < 0) ∧
    ∀ I ∈ T, ParPairFO (fun i => x (I.c i)) u d I.a I.b} with hO
  have hOopen : IsOpen O := by
    have e0 : IsOpen {d : ℝ³ | (∀ t ∈ Zu, 0 < ⟪F.N t, d⟫) ∧ ∀ t ∈ Zd, ⟪F.N t, d⟫ < 0} := by
      have e : {d : ℝ³ | (∀ t ∈ Zu, 0 < ⟪F.N t, d⟫) ∧ ∀ t ∈ Zd, ⟪F.N t, d⟫ < 0} =
          (⋂ t ∈ Zu, {d : ℝ³ | 0 < ⟪F.N t, d⟫}) ∩ ⋂ t ∈ Zd, {d : ℝ³ | ⟪F.N t, d⟫ < 0} := by
        ext d; simp
      rw [e]
      refine IsOpen.inter (isOpen_biInter_finset fun t _ => ?_) (isOpen_biInter_finset fun t _ => ?_)
      · exact isOpen_lt continuous_const (by fun_prop)
      · exact isOpen_lt (by fun_prop) continuous_const
    have e1 : IsOpen {d : ℝ³ | ∀ I ∈ T, ParPairFO (fun i => x (I.c i)) u d I.a I.b} := by
      have : {d : ℝ³ | ∀ I ∈ T, ParPairFO (fun i => x (I.c i)) u d I.a I.b} =
          ⋂ I ∈ T, {d : ℝ³ | ParPairFO (fun i => x (I.c i)) u d I.a I.b} := by
        ext d; simp
      rw [this]
      exact hT.isOpen_biInter fun I _ => isOpen_parPairFO _ _ _ _
    exact e0.inter e1
  have hOne' : O.Nonempty := ⟨d₀, hd₀Z, hpp'⟩
  have hWne : ∀ I ∈ T, Wv (x (I.c (I.a + 1)) - x (I.c I.a)) (x (I.c I.b) - x (I.c I.a)) ≠ 0 :=
    fun I hI => by
      have : NeZero I.k := inferInstance
      obtain ⟨ε, hε⟩ := (ev_parPairFO (hpp' I hI)).exists
      exact wv_aux I.hk hε
  set V : Set ℝ³ := (Set.range fun q : Fin n × Fin n => x q.2 - x q.1) \ {0} ∪
    (fun I : EdgeInst m n S =>
      Wv (x (I.c (I.a + 1)) - x (I.c I.a)) (x (I.c I.b) - x (I.c I.a))) '' T with hV
  have hVfin : V.Finite := ((Set.finite_range _).sdiff).union (hT.image _)
  have hVne : ∀ v ∈ V, v ≠ 0 := by
    rintro v (⟨-, hv⟩ | ⟨I, hI, rfl⟩)
    · exact hv
    · exact hWne I hI
  obtain ⟨d, hdO, hdV⟩ := exists_mem_open_avoid_hyperplanes volume hOopen hOne' hVfin hVne
  have hdpair : ∀ a b, a ≠ b → ⟪x b - x a, d⟫ ≠ 0 := fun a b hab =>
    hdV _ (Or.inl ⟨⟨(a, b), rfl⟩, fun h => hab (hx (sub_eq_zero.1 h).symm)⟩)
  have hdW : ∀ I ∈ T, ⟪Wv (x (I.c (I.a + 1)) - x (I.c I.a)) (x (I.c I.b) - x (I.c I.a)), d⟫ ≠ 0 :=
    fun I hI => hdV _ (Or.inr ⟨I, hI, rfl⟩)
  have hord : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a b : Fin n, (0 < ⟪x b - x a, u + ε • d⟫ ↔
      (0 < ⟪x b - x a, u⟫ ∨ (⟪x b - x a, u⟫ = 0 ∧ 0 < ⟪x b - x a, d⟫))) :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ev_pos_iff_rule _ u d
  obtain ⟨ε₁, h₁⟩ := hord.exists
  have hw1 : ∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, u + ε₁ • d⟫ :=
    fun a b h => (h₁ a b).2 (Or.inl h)
  have hw2 : ∀ a b, a ≠ b → ⟪x b - x a, u + ε₁ • d⟫ ≠ 0 := by
    intro a b hab h0
    have e1 := h₁ a b
    have e2 := h₁ b a
    rw [show x a - x b = -(x b - x a) by abel] at e2
    simp only [inner_neg_left] at e2
    have hd := hdpair a b hab
    have A : ¬(0 < ⟪x b - x a, u⟫ ∨ (⟪x b - x a, u⟫ = 0 ∧ 0 < ⟪x b - x a, d⟫)) :=
      fun h => by have := e1.2 h; linarith
    have B : ¬(0 < -⟪x b - x a, u⟫ ∨ (-⟪x b - x a, u⟫ = 0 ∧ 0 < -⟪x b - x a, d⟫)) :=
      fun h => by have := e2.2 h; linarith
    push Not at A B
    have hu0 : ⟪x b - x a, u⟫ = 0 := by linarith [A.1, B.1]
    have := A.2 hu0
    have := B.2 (by linarith)
    exact hd (by linarith)
  obtain ⟨I, hIT, hIz⟩ := hcov _ hw1 hw2
  have : NeZero I.k := inferInstance
  have hds : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      DepthSepAt (fun i => x (I.c i)) (u + ε • d) I.a I.b := by
    have hpe := ev_parPairFO (hdO.2 I hIT)
    filter_upwards [hpe, hord] with ε hε hε'
    refine depthSepAt_of hε (depthSepZ_congr (fun i j => ?_) hIz)
    have key : ∀ ε' : ℝ, (∀ a b : Fin n, (0 < ⟪x b - x a, u + ε' • d⟫ ↔
        (0 < ⟪x b - x a, u⟫ ∨ (⟪x b - x a, u⟫ = 0 ∧ 0 < ⟪x b - x a, d⟫)))) →
        (⟪x (I.c i), u + ε' • d⟫ < ⟪x (I.c j), u + ε' • d⟫ ↔
          (0 < ⟪x (I.c j) - x (I.c i), u⟫ ∨
            (⟪x (I.c j) - x (I.c i), u⟫ = 0 ∧ 0 < ⟪x (I.c j) - x (I.c i), d⟫))) := by
      intro ε' h
      rw [← h, inner_sub_left, sub_pos]
    rw [key ε₁ h₁, key ε hε']
  refine hasInwardMotion_of_cellTilt_depthSep_torque F hx I.hk I.hc (hcyc I hIT)
    (ev_cellAt_tilt F (U := I.U) (Dn := I.Dn) ?_ ?_) hds (Or.inr (hdW I hIT))
  · intro t ht
    rcases hU I hIT t ht with h | h
    · exact Or.inr ⟨hZu t h, hdO.1.1 t h⟩
    · exact Or.inl h
  · intro t ht
    rcases hD I hIT t ht with h | h
    · exact Or.inr ⟨hZd t h, hdO.1.2 t h⟩
    · exact Or.inl h

end Minimality.SeamT1Pos

namespace Minimality.SeamT1Pos
open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly

  Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.EdgeTieBridge
  Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2 Minimality.T24.ResidueRows
  Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.T24.A1



set_option maxHeartbeats 1000000

/-! ### Seam view 32 at `t = 1`, `kappa > 0` -/

section lits
variable {x : Fin 7 → ℝ³} {B A s t : ℝ}

end lits

end Minimality.SeamT1Pos
