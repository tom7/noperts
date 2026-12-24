module

public import MathlibSubset
public import Minimality.EdgeTieBridge
public import Minimality.Generic.PV.PVReal
public import Minimality.ResidueRows
public import Minimality.Type24WallFoot126
public import Minimality.TieMerge
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MeasureTheory

namespace Minimality.FaceTieBridge
open Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.EdgeTieBridge

variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

/-- **Closed-tie bridge, general edge-on form.**  `u` is any view; `Zu` / `Zd` are finite sets of facets
that are edge-on at `u` (`⟪N t, u⟫ = 0`), to be tilted up / down.  `hOne`: some tilt `d₀` puts all of `Zu` up and
all of `Zd` down.  For each instance in the finite family `T` (rim cell, parallel pair at `u`), every
facet of `U` is strictly up at `u` or in `Zu`, every facet of `Dn` is strictly down or in `Zd`.  Hypothesis
`hcov` is the cover: every strict total refinement `w` of the weak depth order of `u` separates some
instance's depths.  Then there is an inward motion; depth ties at `u` are allowed. -/
theorem hasInwardMotion_edgeOn_closedTie (F : S0xFac m S x) (hx : Function.Injective x) {u : ℝ³}
    (Zu Zd : Finset (Fin m)) (hZu : ∀ t ∈ Zu, ⟪F.N t, u⟫ = 0) (hZd : ∀ t ∈ Zd, ⟪F.N t, u⟫ = 0)
    (hOne : ∃ d₀ : ℝ³, (∀ t ∈ Zu, 0 < ⟪F.N t, d₀⟫) ∧ ∀ t ∈ Zd, ⟪F.N t, d₀⟫ < 0)
    (T : Set (EdgeInst m n S)) (hT : T.Finite)
    (hcyc : ∀ I ∈ T, S0xCycUD S I.c I.U I.Dn)
    (hU : ∀ I ∈ T, ∀ t ∈ I.U, t ∈ Zu ∨ 0 < ⟪F.N t, u⟫)
    (hD : ∀ I ∈ T, ∀ t ∈ I.Dn, t ∈ Zd ∨ ⟪F.N t, u⟫ < 0)
    (hpp : ∀ I ∈ T, ParPairAt (fun i => x (I.c i)) u I.a I.b)
    (hcov : ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b) :
    HasInwardMotion (univ.image x) := by
  set O : Set ℝ³ := {d | (∀ t ∈ Zu, 0 < ⟪F.N t, d⟫) ∧ ∀ t ∈ Zd, ⟪F.N t, d⟫ < 0} with hO
  have hOopen : IsOpen O := by
    have e : O = (⋂ t ∈ Zu, {d : ℝ³ | 0 < ⟪F.N t, d⟫}) ∩ ⋂ t ∈ Zd, {d : ℝ³ | ⟪F.N t, d⟫ < 0} := by
      ext d; simp [O]
    rw [e]
    refine IsOpen.inter (isOpen_biInter_finset fun t _ => ?_) (isOpen_biInter_finset fun t _ => ?_)
    · exact isOpen_lt continuous_const (by fun_prop)
    · exact isOpen_lt (by fun_prop) continuous_const
  have hOne' : O.Nonempty := hOne
  have hWne : ∀ I ∈ T, Wv (x (I.c (I.a + 1)) - x (I.c I.a)) (x (I.c I.b) - x (I.c I.a)) ≠ 0 :=
    fun I hI => wv_aux I.hk (hpp I hI)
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
    have hpe := FaceCircle.ev_parPairAt d (hpp I hIT)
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
    · exact Or.inr ⟨hZu t h, hdO.1 t h⟩
    · exact Or.inl h
  · intro t ht
    rcases hD I hIT t ht with h | h
    · exact Or.inr ⟨hZd t h, hdO.2 t h⟩
    · exact Or.inl h

/-! ### Satisfiability on the explicit type-24 shape `xe` of `SeamInst` (facet `D = 3 = {0,3,4,5}`,
view `u = x 3 - x 0`, the diagonal `03`): `D` is edge-on, the other eight facets are strictly signed. -/

open Minimality.T24.SAT

end Minimality.FaceTieBridge

