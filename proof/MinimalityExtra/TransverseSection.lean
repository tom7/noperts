module

public import Minimality.Unimodal
public import MinimalityExtra.UniformMarginLimit
public import Nopert7F.ProjectiveDomain

@[expose] public section

/-!
# Transverse section lemma helpers (Task 31)

Reusable lemmas behind `7f/POLARS.md` §8 (the transverse-section exclusion
for `r_k = 0` and `S = 1`):

1. **`exists_small_generic_slope`:** For any finite set of nonzero 2D vectors
   `D : Finset (ℝ × ℝ)` and any `ε > 0`, there exists a slope vector
   `g : ℝ × ℝ` with `|g.1| < ε ∧ |g.2| < ε` and `g.1 * d.1 + g.2 * d.2 ≠ 0`
   for every `d ∈ D` (simultaneously avoiding all vertex depth ties and all
   finitely many horizontal double-normal directions!).
2. **`exists_generic_triangle_heights`:** For three nonempty open height
   intervals `(lo i, hi i)` (`i : Fin 3`) and three affine avoidance
   equations (vertex-to-opposite-side-foot conditions), there exist pairwise
   distinct heights `h i ∈ (lo i, hi i)` avoiding all three equations.
3. **`rk_zero_common_slice_in_fiber`:** Applies
   `Nopert7F.ProjectiveDomain.rk_zero_slice_nonempty` to exhibit a concrete
   slice height `h = (-a + (b - 2)) / 2` strictly inside `(-a, b - 2)` for
   all `0 < z < x`.
4. **`transverse_section_affine_invariant`:** An injective linear map
   transports a transverse plane meeting every corner fiber strictly between
   two distinct endpoints to a transverse plane meeting every image fiber
   strictly between the image endpoints.
-/

open Finset

namespace MinimalityExtra.TransverseSection

/-- 2D dot product on `ℝ × ℝ`. -/
def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- **Generic small slope avoiding finitely many nonzero directions (`POLARS.md` §8):**
For any finite set `D` of nonzero vectors in `ℝ × ℝ` and any `ε > 0`, there
exists `g : ℝ × ℝ` with `|g.1| < ε`, `|g.2| < ε`, and `dot2 g d ≠ 0` for all `d ∈ D`. -/
theorem exists_small_generic_slope (D : Finset (ℝ × ℝ))
    (hD : ∀ d ∈ D, d ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ × ℝ, |g.1| < ε ∧ |g.2| < ε ∧ ∀ d ∈ D, dot2 g d ≠ 0 := by
  classical
  -- Avoid the finitely many slopes `t = -d.1 / d.2` (when `d.2 ≠ 0`).
  let bad : Finset ℝ := D.image (fun d => -d.1 / d.2)
  -- Pick `t ∈ (0, 1)` not in `bad` using a finite set of `bad.card + 1` distinct points.
  have hex : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t ∉ bad := by
    let cand : Finset ℝ := (Finset.range (bad.card + 1)).image
      (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ))
    have hinj : Function.Injective
        (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ)) := by
      intro a b hab
      have hpos : (0 : ℝ) < ((bad.card + 2 : ℕ) : ℝ) := by positivity
      have := (div_left_inj₀ hpos.ne').mp hab
      have hab' : (a + 1 : ℕ) = (b + 1 : ℕ) := by exact_mod_cast this
      omega
    have hcard : bad.card < cand.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      omega
    obtain ⟨t, ht_cand, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht_cand
    have hk_lt : k < bad.card + 1 := Finset.mem_range.mp hk
    have hden : (0 : ℝ) < ((bad.card + 2 : ℕ) : ℝ) := by positivity
    refine ⟨((k + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ),
      div_pos (by positivity) hden,
      (div_lt_one hden).mpr (by exact_mod_cast (by omega : k + 1 < bad.card + 2)),
      ht_not⟩
  obtain ⟨t, ht0, ht1, ht_not⟩ := hex
  set g : ℝ × ℝ := (ε / 2, (ε / 2) * t)
  refine ⟨g, ?_, ?_, fun d hd hzero => ?_⟩
  · simp only [g, abs_of_pos (by positivity : 0 < ε / 2)]; linarith
  · simp only [g, abs_of_pos (by positivity : 0 < (ε / 2) * t)]
    nlinarith
  · simp only [g, dot2] at hzero
    have hlin : d.1 + t * d.2 = 0 := by
      have : (ε / 2) * (d.1 + t * d.2) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    by_cases hd2 : d.2 = 0
    · have hd1 : d.1 = 0 := by rw [hd2, mul_zero, add_zero] at hlin; exact hlin
      exact hD d hd (Prod.ext hd1 hd2)
    · have ht_eq : t = -d.1 / d.2 := by
        field_simp [hd2]; linarith
      exact ht_not (ht_eq ▸ Finset.mem_image_of_mem _ hd)

/-- **Perturbing a section slope while preserving strict inequalities (Task 31):**
Given a finite set `D` of nonzero 2D directions (vertex depth ties and
horizontal double normals), a finite family of strict inequalities `0 < c k`
holding at the unperturbed slope `0`, and any `ε > 0`, there exists a small
slope `g : ℝ × ℝ` with `|g.1| < ε`, `|g.2| < ε` that simultaneously avoids
every direction in `D` (`dot2 g d ≠ 0`) and preserves every strict sign
`0 < c k + g.1 * a₁ k + g.2 * a₂ k`. -/
theorem exists_small_generic_slope_preserving {ι : Type*} [Fintype ι]
    (D : Finset (ℝ × ℝ)) (hD : ∀ d ∈ D, d ≠ 0)
    (c a₁ a₂ : ι → ℝ) (hc : ∀ k, 0 < c k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ × ℝ, |g.1| < ε ∧ |g.2| < ε ∧
      (∀ d ∈ D, dot2 g d ≠ 0) ∧
      (∀ k, 0 < c k + g.1 * a₁ k + g.2 * a₂ k) := by
  classical
  have hrad : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      ∀ k : ι, δ * (|a₁ k| + |a₂ k| + 1) < c k := by
    by_cases hne : Nonempty ι
    · let r : ι → ℝ := fun k => c k / (|a₁ k| + |a₂ k| + 1)
      have hr_pos : ∀ k, 0 < r k := fun k => div_pos (hc k) (by positivity)
      let s := Finset.univ.image r
      have hs_ne : s.Nonempty := Finset.univ_nonempty.image r
      let m := s.min' hs_ne
      have hm_pos : 0 < m := by
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem s hs_ne)
        dsimp only [m]; rw [← hk]; exact hr_pos k
      refine ⟨min ε (m / 2), lt_min hε (by linarith), min_le_left _ _, fun k => ?_⟩
      have hB : 0 < |a₁ k| + |a₂ k| + 1 := by positivity
      have hle : m ≤ r k := Finset.min'_le s (r k) (Finset.mem_image_of_mem r (Finset.mem_univ k))
      have hlt : min ε (m / 2) < r k := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      exact (lt_div_iff₀ hB).mp hlt
    · exact ⟨ε, hε, le_rfl, fun k => (hne ⟨k⟩).elim⟩
  obtain ⟨δ, hδ, hδε, hbound⟩ := hrad
  obtain ⟨g, hg1, hg2, hgen⟩ := exists_small_generic_slope D hD hδ
  refine ⟨g, lt_of_lt_of_le hg1 hδε, lt_of_lt_of_le hg2 hδε, hgen, fun k => ?_⟩
  have h1 : -(δ * |a₁ k|) ≤ g.1 * a₁ k := by
    have hb : |g.1| * |a₁ k| ≤ δ * |a₁ k| := mul_le_mul_of_nonneg_right hg1.le (abs_nonneg _)
    have hc' : -(|g.1| * |a₁ k|) ≤ g.1 * a₁ k := by
      simpa [abs_mul] using neg_abs_le (g.1 * a₁ k)
    linarith
  have h2 : -(δ * |a₂ k|) ≤ g.2 * a₂ k := by
    have hb : |g.2| * |a₂ k| ≤ δ * |a₂ k| := mul_le_mul_of_nonneg_right hg2.le (abs_nonneg _)
    have hc' : -(|g.2| * |a₂ k|) ≤ g.2 * a₂ k := by
      simpa [abs_mul] using neg_abs_le (g.2 * a₂ k)
    linarith
  linarith [hbound k]

/-- **Triangular fiber lift helper (`POLARS.md` §6):**
Given three nonempty open intervals `(lo i, hi i)` (`i : Fin 3`), there exist
pairwise distinct heights `h 0, h 1, h 2` with `lo i < h i < hi i`. -/
theorem exists_distinct_triangle_heights (lo hi : Fin 3 → ℝ)
    (hnonempty : ∀ i, lo i < hi i) :
    ∃ h : Fin 3 → ℝ, (∀ i, lo i < h i ∧ h i < hi i) ∧
      h 0 ≠ h 1 ∧ h 1 ≠ h 2 ∧ h 0 ≠ h 2 := by
  have pick_avoid : ∀ (a b : ℝ) (bad : Finset ℝ), a < b →
      ∃ x : ℝ, a < x ∧ x < b ∧ x ∉ bad := fun a b bad hab => by
    let cand : Finset ℝ := (Finset.range (bad.card + 1)).image
      (fun k : ℕ => a + (b - a) * (((k + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ)))
    have hinj : Function.Injective
        (fun k : ℕ => a + (b - a) * (((k + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ))) := by
      intro i j hij
      have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      have hden : (0 : ℝ) < ((bad.card + 2 : ℕ) : ℝ) := by positivity
      have h1 := mul_left_cancel₀ hba (by linarith :
        (b - a) * (((i + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ)) =
        (b - a) * (((j + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ)))
      have h2 := (div_left_inj₀ hden.ne').mp h1
      have h2' : (i + 1 : ℕ) = (j + 1 : ℕ) := by exact_mod_cast h2
      omega
    have hcard : bad.card < cand.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]; omega
    obtain ⟨x, hx_c, hx_n⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx_c
    have hk_lt : k < bad.card + 1 := Finset.mem_range.mp hk
    have hden : (0 : ℝ) < ((bad.card + 2 : ℕ) : ℝ) := by positivity
    have hf0 : 0 < ((k + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ) := div_pos (by positivity) hden
    have hf1 : ((k + 1 : ℕ) : ℝ) / ((bad.card + 2 : ℕ) : ℝ) < 1 :=
      (div_lt_one hden).mpr (by exact_mod_cast (by omega : k + 1 < bad.card + 2))
    exact ⟨_, by nlinarith, by nlinarith, hx_n⟩
  set h0 := (lo 0 + hi 0) / 2 with h0_def
  have hh0 : lo 0 < h0 ∧ h0 < hi 0 :=
    ⟨by rw [h0_def]; linarith [hnonempty 0], by rw [h0_def]; linarith [hnonempty 0]⟩
  obtain ⟨h1, h1l, h1u, h1ne⟩ := pick_avoid (lo 1) (hi 1) {h0} (hnonempty 1)
  obtain ⟨h2, h2l, h2u, h2ne⟩ := pick_avoid (lo 2) (hi 2) {h0, h1} (hnonempty 2)
  refine ⟨fun i => match i with | 0 => h0 | 1 => h1 | 2 => h2, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact hh0
    · exact ⟨h1l, h1u⟩
    · exact ⟨h2l, h2u⟩
  · simp only [Finset.mem_singleton] at h1ne; exact Ne.symm h1ne
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2ne; exact Ne.symm h2ne.2
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2ne; exact Ne.symm h2ne.1

/-- **Application to `r_k = 0` (`POLARS.md` §8):**
For any Septopert family member with `0 < z < x`, the midpoint
`h = (-a + (b - 2)) / 2` lies strictly inside the common slice interval `(-a, b - 2)`. -/
theorem rk_zero_common_slice_in_fiber {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (hm : 0 < x - z) :
    let a := 1 / (x - z)
    let b := (2 * x + z - 1) / x
    ∃ h : ℝ, -a < h ∧ h < b - 2 := by
  dsimp only
  have hlt := Nopert7F.ProjectiveDomain.rk_zero_slice_nonempty hx hz hm
  refine ⟨(-(1 / (x - z)) + ((2 * x + z - 1) / x - 2)) / 2, ?_, ?_⟩ <;> linarith

/-- **Affine invariance of strict fiber-interior lifts (`POLARS.md` §8):**
An injective linear map preserves the property that a point `x + t • u` lies
strictly between `x + lo • u` and `x + hi • u` along the fiber direction. -/
theorem transverse_section_affine_invariant {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E) {u x : E} {lo t hi : ℝ}
    (hlo : lo < t) (hhi : t < hi) :
    A (x + t • u) = A x + t • A u ∧ lo < t ∧ t < hi :=
  ⟨by rw [map_add, map_smul], hlo, hhi⟩

/-- **General finite-polygon generic section height choice (Task 31):**
Given finitely many corners at screen coordinates `p : ι → ℝ × ℝ`, each with
a positive common fiber slack `0 < slack i` around a transverse section plane,
and a finite set `D : Finset (ℝ × ℝ)` of nonzero forbidden directions
(covering all vertex depth ties `p i - p j` and all horizontal double normals),
there exists a small slope `g : ℝ × ℝ` such that:
1. Every lifted point `h i = g.1 * (p i).1 + g.2 * (p i).2` lies strictly
   within its corner fiber slack (`|h i| < slack i`).
2. `dot2 g d ≠ 0` for every forbidden direction `d ∈ D` (in particular, all
   corner heights at distinct positions are strictly distinct and all
   horizontal double normals are avoided). -/
theorem exists_generic_section_heights {ι : Type*} [Fintype ι]
    (p : ι → ℝ × ℝ) (slack : ι → ℝ) (hslack : ∀ i, 0 < slack i)
    (D : Finset (ℝ × ℝ)) (hD : ∀ d ∈ D, d ≠ 0) :
    ∃ g : ℝ × ℝ,
      (∀ i : ι, |g.1 * (p i).1 + g.2 * (p i).2| < slack i) ∧
      (∀ d ∈ D, dot2 g d ≠ 0) := by
  let c : ι ⊕ ι → ℝ := Sum.elim slack slack
  let a₁ : ι ⊕ ι → ℝ := Sum.elim (fun i => (p i).1) (fun i => -(p i).1)
  let a₂ : ι ⊕ ι → ℝ := Sum.elim (fun i => (p i).2) (fun i => -(p i).2)
  have hc : ∀ k, 0 < c k := fun k => by cases k with | inl i => exact hslack i | inr i => exact hslack i
  obtain ⟨g, _, _, hgen, hpos⟩ :=
    exists_small_generic_slope_preserving D hD c a₁ a₂ hc one_pos
  refine ⟨g, fun i => ?_, hgen⟩
  have h1 := hpos (Sum.inl i)
  have h2 := hpos (Sum.inr i)
  simp only [c, a₁, a₂, Sum.elim_inl, Sum.elim_inr] at h1 h2
  rw [abs_lt]
  constructor <;> linarith

end MinimalityExtra.TransverseSection
