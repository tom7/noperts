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

end Minimality.EdgeTieBridge
