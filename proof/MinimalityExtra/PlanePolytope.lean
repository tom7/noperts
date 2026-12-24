module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# The vertices of a polytope given by planes

Let `K = {x | ∀ f, ⟪N f, x⟫ ≤ c}` be bounded, and let the points `v i` lie in `K`. If every point of `K` that lies on
three planes with independent normals is one of the points `v i`, then `K` is the convex hull of the points `v i`.
-/

@[expose] public section

namespace MinimalityExtra
open scoped RealInnerProductSpace

namespace PlanePolytope

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {m n : ℕ} {N : Fin m → E} {c : ℝ} {v : Fin n → E}

theorem isClosed_planes : IsClosed {x : E | ∀ f, ⟪N f, x⟫ ≤ c} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_le (by fun_prop) continuous_const

theorem convex_planes : Convex ℝ {x : E | ∀ f, ⟪N f, x⟫ ≤ c} := by
  simp only [Set.ofPred_forall]
  exact convex_iInter fun f => convex_halfSpace_le (innerₗ E (N f)).isLinear c

/-- At an extreme point the normals of the planes through it span the space. -/
theorem span_tight {x : E} (hx : x ∈ {x : E | ∀ f, ⟪N f, x⟫ ≤ c}.extremePoints ℝ) :
    Submodule.span ℝ (N '' {f | ⟪N f, x⟫ = c}) = ⊤ := by
  by_contra hne
  obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).mp (mt Submodule.orthogonal_eq_bot_iff.mp hne)
  have ht : ∀ f, ⟪N f, x⟫ = c → ⟪N f, d⟫ = 0 := fun f hf =>
    (Submodule.mem_orthogonal _ _).mp hd _ (Submodule.subset_span ⟨f, hf, rfl⟩)
  have hev : ∀ f, ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0), ⟪N f, x + e • d⟫ ≤ c ∧ ⟪N f, x - e • d⟫ ≤ c := by
    intro f
    simp only [inner_add_right, inner_sub_right, inner_smul_right]
    rcases (hx.1 f).lt_or_eq with h | h
    · have h1 : Filter.Tendsto (fun e : ℝ => ⟪N f, x⟫ + e * ⟪N f, d⟫) (nhds 0) (nhds ⟪N f, x⟫) := by
        have : Continuous fun e : ℝ => ⟪N f, x⟫ + e * ⟪N f, d⟫ := by fun_prop
        simpa using this.tendsto 0
      have h2 : Filter.Tendsto (fun e : ℝ => ⟪N f, x⟫ - e * ⟪N f, d⟫) (nhds 0) (nhds ⟪N f, x⟫) := by
        have : Continuous fun e : ℝ => ⟪N f, x⟫ - e * ⟪N f, d⟫ := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [((h1.eventually (gt_mem_nhds h)).and (h2.eventually (gt_mem_nhds h))).filter_mono nhdsWithin_le_nhds]
        with e he using ⟨he.1.le, he.2.le⟩
    · filter_upwards with e
      rw [ht f h, h]; simp
  obtain ⟨e, he, he0⟩ := ((Filter.eventually_all.mpr hev).and self_mem_nhdsWithin).exists
  have he0' : (0 : ℝ) < e := he0
  have hmem : x ∈ openSegment ℝ (x + e • d) (x - e • d) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  have := hx.2 (fun f => (he f).1) (fun f => (he f).2) hmem
  have h0 : e • d = 0 := by simpa using this
  exact (smul_ne_zero he0'.ne' hd0) h0

/-- An extreme point lies on three planes with independent normals. -/
theorem exists_three {x : E} (hx : x ∈ {x : E | ∀ f, ⟪N f, x⟫ ≤ c}.extremePoints ℝ) :
    ∃ g : Fin 3 → Fin m, (∀ k, ⟪N (g k), x⟫ = c) ∧ LinearIndependent ℝ fun k => N (g k) := by
  obtain ⟨b, hb, hs, hi⟩ := exists_linearIndependent ℝ (N '' {f | ⟪N f, x⟫ = c})
  rw [span_tight hx] at hs
  have hf : Fintype b := ((Set.toFinite _).subset hb).fintype
  have hc : Fintype.card b = 3 := by
    have := finrank_span_eq_card hi
    rw [Subtype.range_coe, hs, finrank_top, finrank_euclideanSpace_fin] at this
    exact this.symm
  let e : Fin 3 ≃ b := (Fintype.equivFinOfCardEq hc).symm
  choose g hg using fun k => hb (e k).2
  refine ⟨g, fun k => (hg k).1, ?_⟩
  have : (fun k => N (g k)) = (fun y : b => (y : E)) ∘ e := funext fun k => (hg k).2
  rw [this]
  exact hi.comp _ e.injective

theorem eq_of_three {a b d x y : E} (h : LinearIndependent ℝ ![a, b, d]) (h0 : ⟪a, x⟫ = ⟪a, y⟫)
    (h1 : ⟪b, x⟫ = ⟪b, y⟫) (h2 : ⟪d, x⟫ = ⟪d, y⟫) : x = y := by
  have hs := h.span_eq_top_of_card_eq_finrank (by simp)
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  have : x - y ∈ (Submodule.span ℝ (Set.range ![a, b, d]))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, rfl⟩ := hz
      fin_cases k <;> simp [inner_sub_right, h0, h1, h2]
    | zero => simp
    | add _ _ _ _ p q => rw [inner_add_left, p, q, add_zero]
    | smul r _ _ p => rw [inner_smul_left, p, mul_zero]
  rw [hs, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at this
  rw [this, inner_zero_left]

theorem hull_eq (hb : Bornology.IsBounded {x : E | ∀ f, ⟪N f, x⟫ ≤ c}) (hv : ∀ i f, ⟪N f, v i⟫ ≤ c)
    (h : ∀ x : E, (∀ f, ⟪N f, x⟫ ≤ c) → ∀ g : Fin 3 → Fin m, (∀ k, ⟪N (g k), x⟫ = c) →
      LinearIndependent ℝ (fun k => N (g k)) → ∃ i, v i = x) :
    convexHull ℝ (Set.range v) = {x : E | ∀ f, ⟪N f, x⟫ ≤ c} := by
  refine (convexHull_min (by rintro _ ⟨i, rfl⟩; exact hv i) convex_planes).antisymm ?_
  have hk := Metric.isCompact_of_isClosed_isBounded (isClosed_planes (N := N) (c := c)) hb
  rw [← closure_convexHull_extremePoints hk convex_planes]
  refine closure_minimal (convexHull_mono fun x hx => ?_) ((Set.finite_range v).isClosed_convexHull ℝ)
  obtain ⟨g, h1, h2⟩ := exists_three hx
  obtain ⟨i, hi⟩ := h x hx.1 g h1 h2
  exact ⟨i, hi⟩

end PlanePolytope

end MinimalityExtra
