module

public import Minimality.EdgeTiltBD
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MeasureTheory

namespace Minimality.EdgeTieBridge
open Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt

variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

/-- Generic avoidance: an open nonempty set of a finite-dimensional inner product space minus
finitely many hyperplanes `⟪v, d⟫ = 0` (`v ≠ 0`) is nonempty. -/
theorem exists_mem_open_avoid_hyperplanes {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {O : Set E} (hO : IsOpen O) (hne : O.Nonempty) {V : Set E} (hV : V.Finite)
    (hv : ∀ v ∈ V, v ≠ 0) : ∃ d ∈ O, ∀ v ∈ V, ⟪v, d⟫ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hsub : O ⊆ ⋃ v ∈ V, ((ℝ ∙ v)ᗮ : Set E) := by
    intro d hd
    obtain ⟨v, hvV, hv0⟩ := hcon d hd
    simp only [Set.mem_iUnion]
    exact ⟨v, hvV, by simpa [Submodule.mem_orthogonal_singleton_iff_inner_right] using hv0⟩
  have h0 : μ (⋃ v ∈ V, ((ℝ ∙ v)ᗮ : Set E)) = 0 := by
    rw [measure_biUnion_null_iff hV.countable]
    intro v hvV
    apply Measure.addHaar_submodule μ
    intro htop
    have : v ∈ (ℝ ∙ v)ᗮ := by rw [htop]; trivial
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at this
    exact hv v hvV (inner_self_eq_zero.1 this)
  exact (hO.measure_pos μ hne).ne' (measure_mono_null hsub h0)

/-- Depth-separation depends only on the strict order of the values. -/
theorem depthSepZ_congr {k : ℕ} {z z' : ZMod k → ℝ} {a c : ZMod k}
    (h : ∀ i j, z i < z j ↔ z' i < z' j) (hz : DepthSepZ z a c) : DepthSepZ z' a c := by
  unfold DepthSepZ at *
  simpa only [h] using hz

/-- The eventual sign rule of an affine function `⟪v, u + ε d⟫`. -/
theorem ev_pos_iff_rule (v u d : ℝ³) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (0 < ⟪v, u + ε • d⟫ ↔
      (0 < ⟪v, u⟫ ∨ (⟪v, u⟫ = 0 ∧ 0 < ⟪v, d⟫))) := by
  have hc : Continuous fun ε : ℝ => ⟪v, u + ε • d⟫ := by fun_prop
  rcases lt_trichotomy (⟪v, u⟫) 0 with h | h | h
  · have : ∀ᶠ ε in 𝓝 (0 : ℝ), ⟪v, u + ε • d⟫ < 0 :=
      hc.continuousAt.eventually (gt_mem_nhds (by simpa using h))
    filter_upwards [nhdsWithin_le_nhds this] with ε hε
    constructor
    · intro h'; linarith
    · rintro (h' | ⟨h', -⟩) <;> linarith
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [inner_add_right, inner_smul_right, h, zero_add, lt_self_iff_false, true_and,
      false_or]
    exact ⟨fun h' => pos_of_mul_pos_right h' (le_of_lt hε), fun h' => mul_pos hε h'⟩
  · have : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < ⟪v, u + ε • d⟫ :=
      hc.continuousAt.eventually (lt_mem_nhds (by simpa using h))
    filter_upwards [nhdsWithin_le_nhds this] with ε hε
    exact ⟨fun _ => Or.inl h, fun _ => hε⟩

theorem wv_aux {k : ℕ} [NeZero k] (hk : 3 ≤ k) {c : ZMod k → Fin n} {u : ℝ³} {a b : ZMod k}
    (h : ParPairAt (fun i => x (c i)) u a b) :
    Wv (x (c (a + 1)) - x (c a)) (x (c b) - x (c a)) ≠ 0 :=
  Wv_ne_zero_of_parPairAt (p := fun i => x (c i)) (by omega) h

/-- Order data of a rim cell with a parallel pair (an "instance"). -/
structure EdgeInst (m n : ℕ) (S : Fin m → Finset (Fin n)) where
  k : ℕ
  hk : 3 ≤ k
  c : ZMod k → Fin n
  hc : Function.Injective c
  U : Finset (Fin m)
  Dn : Finset (Fin m)
  a : ZMod k
  b : ZMod k

instance {m n : ℕ} {S : Fin m → Finset (Fin n)} (I : EdgeInst m n S) : NeZero I.k :=
  ⟨by have := I.hk; omega⟩

/-- **Closed-face tie bridge (open-wedge form).**  Edge view `u = x J - x p` of `pJ = F₁ ∩ F₂`
(`v₁ ∉ F₁`, `v₂ ∉ F₂`).  `S` is a finite family of instances (rim cell with `S0xCycUD`, facets
strictly signed at `u`, parallel pair at `u`) such that every strict total refinement `w` of the
weak depth order of `u` (all `⟪x b - x a, w⟫ ≠ 0`, `⟪x b - x a, u⟫ > 0 → ⟪x b - x a, w⟫ > 0`) makes
the depths of some instance strictly separated.  Then Rupert: the depth gaps of `u` itself may
tie. -/
theorem isRupert_edgeView_closedTie (F : S0xFac m S x) (hx : Function.Injective x)
    {F₁ F₂ : Fin m} {p J v₁ v₂ : Fin n}
    (hp₁ : p ∈ S F₁) (hp₂ : p ∈ S F₂) (hJ₁ : J ∈ S F₁) (hJ₂ : J ∈ S F₂)
    (hv₁' : v₁ ∉ S F₁) (hv₂' : v₂ ∉ S F₂)
    (T : Set (EdgeInst m n S)) (hT : T.Finite)
    (hcyc : ∀ I ∈ T, S0xCycUD S I.c I.U I.Dn)
    (hU : ∀ I ∈ T, ∀ t ∈ I.U, 0 < ⟪F.N t, x J - x p⟫)
    (hD : ∀ I ∈ T, ∀ t ∈ I.Dn, t ≠ F₁ → t ≠ F₂ → ⟪F.N t, x J - x p⟫ < 0)
    (hpp : ∀ I ∈ T, ParPairAt (fun i => x (I.c i)) (x J - x p) I.a I.b)
    (hcov : ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, x J - x p⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b) :
    IsRupert (univ.image x) := by
  set u := x J - x p with hu
  -- the wedge
  set O : Set ℝ³ := {d | ⟪F.N F₁, d⟫ < 0 ∧ ⟪F.N F₂, d⟫ < 0} with hO
  have hOopen : IsOpen O := by
    have c1 : Continuous fun d : ℝ³ => ⟪F.N F₁, d⟫ := by fun_prop
    have c2 : Continuous fun d : ℝ³ => ⟪F.N F₂, d⟫ := by fun_prop
    exact (isOpen_lt c1 continuous_const).inter (isOpen_lt c2 continuous_const)
  have hOne : O.Nonempty := by
    refine ⟨(1 : ℝ) • (x v₁ - x p) + (x v₂ - x p), ?_, ?_⟩
    · exact evTilt_back₁ F hp₁ hv₁' v₂ one_pos
    · exact evTilt_back₂ F hp₂ v₁ hv₂' zero_le_one
  -- the bad vectors
  have hWne : ∀ I ∈ T, Wv (x (I.c (I.a + 1)) - x (I.c I.a)) (x (I.c I.b) - x (I.c I.a)) ≠ 0 :=
    fun I hI => by
      exact wv_aux I.hk (hpp I hI)
  set V : Set ℝ³ := (Set.range fun q : Fin n × Fin n => x q.2 - x q.1) \ {0} ∪
    (fun I : EdgeInst m n S =>
      Wv (x (I.c (I.a + 1)) - x (I.c I.a)) (x (I.c I.b) - x (I.c I.a))) '' T with hV
  have hVfin : V.Finite :=
    ((Set.finite_range _).sdiff).union (hT.image _)
  have hVne : ∀ v ∈ V, v ≠ 0 := by
    rintro v (⟨-, hv⟩ | ⟨I, hI, rfl⟩)
    · exact hv
    · exact hWne I hI
  obtain ⟨d, hdO, hdV⟩ := exists_mem_open_avoid_hyperplanes volume hOopen hOne hVfin hVne
  have hdpair : ∀ a b, a ≠ b → ⟪x b - x a, d⟫ ≠ 0 := fun a b hab =>
    hdV _ (Or.inl ⟨⟨(a, b), rfl⟩, fun h => hab (hx (sub_eq_zero.1 h).symm)⟩)
  have hdW : ∀ I ∈ T, ⟪Wv (x (I.c (I.a + 1)) - x (I.c I.a)) (x (I.c I.b) - x (I.c I.a)), d⟫ ≠ 0 :=
    fun I hI => hdV _ (Or.inr ⟨I, hI, rfl⟩)
  -- eventual order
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
  refine isRupert_of_cellTilt_depthSep_torque F hx I.hk I.hc (hcyc I hIT)
    (ev_cellAt_tilt F (fun t ht => Or.inl (hU I hIT t ht)) ?_) hds (Or.inr (hdW I hIT))
  intro t ht
  by_cases h1 : t = F₁
  · subst h1
    exact Or.inr ⟨by rw [F.inner_sub, F.zero _ _ hJ₁, F.zero _ _ hp₁, sub_zero], hdO.1⟩
  by_cases h2 : t = F₂
  · subst h2
    exact Or.inr ⟨by rw [F.inner_sub, F.zero _ _ hJ₂, F.zero _ _ hp₂, sub_zero], hdO.2⟩
  exact Or.inl (hD I hIT t ht h1 h2)

end Minimality.EdgeTieBridge
