module

public import Nopert
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Similar finite point sets, and noperts that are not isolated

To show that a solid with vertices `v i` is not an isolated nopert, move the vertices linearly,
`v i + t • u i`, so that one distance stays and another changes.  The ratio of those two distances is
then not one of the finitely many ratios of distances of `v`, so the moved solid is not similar.
-/

namespace Noperts

open Filter
open scoped Topology Pointwise

/-- Two finite sets are similar: a map that multiplies all distances by one positive number takes one onto the
other. -/
def Similar (A B : Finset ℝ³) : Prop :=
  ∃ (f : ℝ³ → ℝ³) (s : ℝ), 0 < s ∧ (∀ x y, dist (f x) (f y) = s * dist x y) ∧ A.image f = B

variable {ι : Type*} [Fintype ι]

/-- Vertices `w t` that tend to `v` with `dist (w t i) (w t j) / dist (w t k) (w t m)` different from its
value at `v` are eventually not similar to `v`. -/
theorem eventually_not_similar {α : Type*} {l : Filter α} (v : ι → ℝ³) (w : α → ι → ℝ³)
    (hw : Tendsto w l (𝓝 v)) (i j k m : ι) (hkm : v k ≠ v m)
    (hne : ∀ᶠ t in l, dist (w t i) (w t j) * dist (v k) (v m) ≠ dist (v i) (v j) * dist (w t k) (w t m)) :
    ∀ᶠ t in l, ¬ Similar (Finset.univ.image (w t)) (Finset.univ.image v) := by
  have hd : 0 < dist (v k) (v m) := dist_pos.mpr hkm
  have happ : ∀ a, Tendsto (fun t => w t a) l (𝓝 (v a)) := fun a => tendsto_pi_nhds.mp hw a
  set R : Set ℝ := Set.range fun q : ι × ι × ι × ι => dist (v q.1) (v q.2.1) / dist (v q.2.2.1) (v q.2.2.2)
  set r0 := dist (v i) (v j) / dist (v k) (v m)
  have hR : (R \ {r0})ᶜ ∈ 𝓝 r0 :=
    ((Set.finite_range _).subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  have hlim : Tendsto (fun t => dist (w t i) (w t j) / dist (w t k) (w t m)) l (𝓝 r0) :=
    ((happ i).dist (happ j)).div ((happ k).dist (happ m)) hd.ne'
  have hpos : ∀ᶠ t in l, 0 < dist (w t k) (w t m) := ((happ k).dist (happ m)).eventually_const_lt hd
  filter_upwards [hlim.eventually_mem hR, hpos, hne] with t h1 h2 h3
  rintro ⟨f, s, hs, hf, himg⟩
  have hσ : ∀ a, ∃ b, v b = f (w t a) := fun a => by
    have : f (w t a) ∈ Finset.univ.image v :=
      himg ▸ Finset.mem_image_of_mem f (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    simpa using this
  choose σ hσ using hσ
  have hmem : dist (w t i) (w t j) / dist (w t k) (w t m) ∈ R := by
    refine ⟨(σ i, σ j, σ k, σ m), ?_⟩
    simp only [hσ, hf]
    exact mul_div_mul_left _ _ hs.ne'
  have e : dist (w t i) (w t j) / dist (w t k) (w t m) = r0 := by
    by_contra hc
    exact h1 ⟨hmem, hc⟩
  exact h3 ((div_eq_div_iff h2.ne' hd.ne').mp e)

omit [Fintype ι] in
/-- The vertices `v a + t • u a` tend to `v a`. -/
theorem tendsto_line (v u : ι → ℝ³) : Tendsto (fun t : ℝ => fun a => v a + t • u a) (𝓝[>] 0) (𝓝 v) := by
  refine tendsto_pi_nhds.mpr fun a => tendsto_nhdsWithin_of_tendsto_nhds ?_
  have h : Continuous fun t : ℝ => v a + t • u a := by fun_prop
  simpa using h.tendsto 0

/-- A linear motion that changes a vector changes its length, at once. -/
theorem eventually_norm_add_smul_ne (a b : ℝ³) (hb : b ≠ 0) : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖a + t • b‖ ≠ ‖a‖ := by
  have key : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * inner ℝ a b + t * ‖b‖ ^ 2 ≠ 0 := by
    have hb2 : (0 : ℝ) < ‖b‖ ^ 2 := by positivity
    by_cases h : inner ℝ a b = (0 : ℝ)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h, mul_zero, zero_add]
      exact (mul_pos ht hb2).ne'
    · have hc : Continuous fun t : ℝ => 2 * inner ℝ a b + t * ‖b‖ ^ 2 := by fun_prop
      have := (hc.tendsto 0).eventually_ne (show 2 * inner ℝ a b + 0 * ‖b‖ ^ 2 ≠ 0 by simpa using h)
      exact nhdsWithin_le_nhds this
  filter_upwards [key, self_mem_nhdsWithin] with t ht (htp : 0 < t) e
  apply ht
  have h := congrArg (· ^ 2) e
  simp only [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  have : t * (2 * inner ℝ a b + t * ‖b‖ ^ 2) = 0 := by linear_combination h
  exact (mul_eq_zero.mp this).resolve_left htp.ne'

/-- Non-coplanarity is open. -/
theorem eventually_not_coplanar {α : Type*} {l : Filter α} (v : ι → ℝ³) (w : α → ι → ℝ³)
    (hw : Tendsto w l (𝓝 v)) (hv : ¬ Coplanar ℝ (Finset.univ.image v : Set ℝ³)) :
    ∀ᶠ t in l, ¬ Coplanar ℝ (Finset.univ.image (w t) : Set ℝ³) := by
  simp only [coplanar_iff_finrank_le_two, not_le, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    vectorSpan_def] at hv ⊢
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range v -ᵥ Set.range v)
  replace hv : 2 < Module.finrank ℝ (Submodule.span ℝ b) := by rw [hspan]; exact hv
  have : Fintype b := ((Set.finite_range v).vsub (Set.finite_range v) |>.subset hb).fintype
  rw [finrank_span_set_eq_card hli, Set.toFinset_card] at hv
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := b) (by rw [Fintype.card_fin]; omega)
  have hp : ∀ n : Fin 3, ∃ p : ι × ι, v p.1 - v p.2 = (e n : ℝ³) := fun n => by
    obtain ⟨x, ⟨a, rfl⟩, y, ⟨c, rfl⟩, h⟩ := Set.mem_vsub.mp (hb (e n).2)
    exact ⟨(a, c), h⟩
  choose p hp using hp
  have h0 : LinearIndependent ℝ fun n => v (p n).1 - v (p n).2 := by
    simp only [hp]
    exact hli.comp e e.injective
  have hlim : Tendsto (fun t n => w t (p n).1 - w t (p n).2) l (𝓝 fun n => v (p n).1 - v (p n).2) :=
    tendsto_pi_nhds.mpr fun n => (tendsto_pi_nhds.mp hw _).sub (tendsto_pi_nhds.mp hw _)
  filter_upwards [hlim.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h0)] with t ht
  have hle : Submodule.span ℝ (Set.range fun n => w t (p n).1 - w t (p n).2) ≤
      Submodule.span ℝ (Set.range (w t) -ᵥ Set.range (w t)) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨n, rfl⟩
    exact Set.vsub_mem_vsub (Set.mem_range_self _) (Set.mem_range_self _)
  exact lt_of_lt_of_le (show 2 < Module.finrank ℝ (Submodule.span ℝ (Set.range fun n => w t (p n).1 - w t (p n).2)) by
    rw [finrank_span_eq_card ht, Fintype.card_fin]; norm_num) (Submodule.finrank_mono hle)

/-- **A solid that can be moved through non-Rupert solids is not an isolated nopert.**  If the solids with
vertices `v a + t • u a` are not Rupert for small `t > 0`, the motion keeps the distance from vertex `k` to
vertex `m` (`u k = u m`) and moves vertices `i` and `j` differently (`u i ≠ u j`), then within every `ε` of `v`
there are noperts that are not similar to `v`. -/
theorem exists_nopert_not_similar_near (v u : ι → ℝ³) (i j k m : ι) (hkm : v k ≠ v m) (hu : u k = u m)
    (hij : u i ≠ u j) (hcop : ¬ Coplanar ℝ (Finset.univ.image v : Set ℝ³))
    (hR : ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ IsRupert (Finset.univ.image fun a => v a + t • u a))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v' : ι → ℝ³, IsNopert (Finset.univ.image v') ∧ (∀ a, dist (v' a) (v a) < ε) ∧
      ¬ Similar (Finset.univ.image v') (Finset.univ.image v) := by
  have hne : ∀ᶠ t : ℝ in 𝓝[>] 0,
      dist (v i + t • u i) (v j + t • u j) * dist (v k) (v m) ≠
        dist (v i) (v j) * dist (v k + t • u k) (v m + t • u m) := by
    filter_upwards [eventually_norm_add_smul_ne (v i - v j) (u i - u j) (sub_ne_zero.mpr hij)] with t ht e
    rw [hu, dist_add_right] at e
    have := mul_right_cancel₀ (dist_pos.mpr hkm).ne' e
    rw [dist_eq_norm, dist_eq_norm,
      show v i + t • u i - (v j + t • u j) = (v i - v j) + t • (u i - u j) by module] at this
    exact ht this
  have hclose : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a, dist (v a + t • u a) (v a) < ε :=
    eventually_all.mpr fun a =>
      (tendsto_pi_nhds.mp (tendsto_line v u) a).eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨t, h1, h2, h3, h4⟩ := (hR.and ((eventually_not_coplanar v _ (tendsto_line v u) hcop).and (hclose.and
    (eventually_not_similar v _ (tendsto_line v u) i j k m hkm hne)))).exists
  exact ⟨_, ⟨h2, h1⟩, h3, h4⟩


end Noperts
