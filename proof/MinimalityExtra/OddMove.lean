module

public import MinimalityExtra.DifferenceBody
public import MinimalityExtra.OddMoveStatements
public import Rupert.Similarity
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Odd moves of a centrally symmetric solid

Let `C` be a solid with vertices `v i`, symmetric about the origin, and let `d` be an odd move (`IsOddMove`). For
`0 ≤ t ≤ 1` let `K` be the solid with the vertices `v i + t d i`.

* `K - K = 2 C`. In the direction `n` let `v i` be a highest vertex of `C`. Then `v i + t d i` is a highest and
  `-v i + t d i` a lowest vertex of `K`. Their difference is `2 v i`. So `K` has the same width as `C` in every
  direction, and the difference body of `K` is that of `C` (`hull_differences`).
* So if `C` is a nopert, so is `K`.
* For `t < 1` a vertex that was the only highest one in some direction still is. So `K` has as many vertices as `C`.
* If `K` were similar to `C`, it would have a center `c`. The highest and the lowest vertex, in a direction where
  `v i` is the only highest vertex of `C`, are then opposite, so `t d i = c` for all `i`, and the move is a translation.

Odd moves come from summands. If `C = A + B`, then `K = A - B` satisfies `K - K = 2 C`, and `K` is a shifted copy of `C`
only if `B` has a center. Conversely `C` is the sum of `K / 2` and `-K / 2`. So there is no odd move exactly if all
summands of `C` are centrally symmetric. Examples are the solids whose only summands are their own shrunk copies,
and the solids whose faces are all parallelograms.
-/

@[expose] public section

namespace MinimalityExtra.OddMove

open scoped RealInnerProductSpace Pointwise
open Set

variable {ι : Type}

theorem exists_inner (f : ℝ³ →L[ℝ] ℝ) : ∃ n : ℝ³, ∀ x, f x = ⟪n, x⟫ :=
  ⟨(InnerProductSpace.toDual ℝ ℝ³).symm f, fun x => by simp⟩

/-- A vertex of a solid is the only highest one in some direction. -/
theorem exists_expose [Finite ι] {v : ι → ℝ³} (hv : ConvexIndependent ℝ v) (i : ι) :
    ∃ n : ℝ³, ∀ j, j ≠ i → ⟪n, v j⟫ < ⟪n, v i⟫ := by
  have h1 : v i ∉ convexHull ℝ (v '' {j | j ≠ i}) := fun h => hv _ i h rfl
  have h2 : IsClosed (convexHull ℝ (v '' {j | j ≠ i})) := (toFinite _).isClosed_convexHull ℝ
  obtain ⟨f, u, h3, h4⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) h2 h1
  obtain ⟨n, hn⟩ := exists_inner f
  refine ⟨n, fun j hj => ?_⟩
  rw [← hn, ← hn]
  exact (h3 _ (subset_convexHull ℝ _ ⟨j, hj, rfl⟩)).trans h4

theorem inner_lt_of_hull {S : Set ℝ³} {n x : ℝ³} {a : ℝ} (h : ∀ y ∈ S, ⟪n, y⟫ < a)
    (hx : x ∈ convexHull ℝ S) : ⟪n, x⟫ < a := by
  refine convexHull_min (t := {y | ⟪n, y⟫ < a}) h ?_ hx
  exact convex_halfSpace_lt ⟨fun x y => inner_add_right _ _ _, fun c x => by simp [inner_smul_right]⟩ a

theorem inner_le_of_hull {S : Set ℝ³} {n x : ℝ³} {a : ℝ} (h : ∀ y ∈ S, ⟪n, y⟫ ≤ a)
    (hx : x ∈ convexHull ℝ S) : ⟪n, x⟫ ≤ a := by
  refine convexHull_min (t := {y | ⟪n, y⟫ ≤ a}) h ?_ hx
  exact convex_halfSpace_le ⟨fun x y => inner_add_right _ _ _, fun c x => by simp [inner_smul_right]⟩ a

theorem convexIndependent_of_expose {w : ι → ℝ³} (h : ∀ i, ∃ n : ℝ³, ∀ j, j ≠ i → ⟪n, w j⟫ < ⟪n, w i⟫) :
    ConvexIndependent ℝ w := by
  intro s i hi
  by_contra his
  obtain ⟨n, hn⟩ := h i
  refine lt_irrefl _ (inner_lt_of_hull (n := n) (a := ⟪n, w i⟫) ?_ hi)
  rintro _ ⟨j, hj, rfl⟩
  exact hn j fun e => his (e ▸ hj)

/-- The only highest point of the hull is the only highest vertex. -/
theorem eq_of_expose {v : ι → ℝ³} {i : ι} {n : ℝ³} (hn : ∀ j, j ≠ i → ⟪n, v j⟫ < ⟪n, v i⟫) {y : ℝ³}
    (hy : y ∈ convexHull ℝ (range v)) (h : ⟪n, v i⟫ ≤ ⟪n, y⟫) : y = v i := by
  have h1 : Convex ℝ {y | y = v i ∨ ⟪n, y⟫ < ⟪n, v i⟫} := by
    refine convex_iff_forall_pos.mpr ?_
    rintro x hx y hy a b ha hb hab
    have h2 : ∀ z : ℝ³, z = v i ∨ ⟪n, z⟫ < ⟪n, v i⟫ → ⟪n, z⟫ ≤ ⟪n, v i⟫ := by
      rintro z (rfl | hz)
      exacts [le_rfl, hz.le]
    have hxy : a * ⟪n, v i⟫ + b * ⟪n, v i⟫ = ⟪n, v i⟫ := by rw [← add_mul, hab, one_mul]
    simp only [mem_ofPred_eq, inner_add_right, inner_smul_right]
    rcases hx with hx | hx
    · rcases hy with hy | hy
      · left; rw [hx, hy, ← add_smul, hab, one_smul]
      · right; rw [hx]; nlinarith only [hb, hxy, hy]
    · right; nlinarith [h2 y hy]
  have h3 : range v ⊆ {y | y = v i ∨ ⟪n, y⟫ < ⟪n, v i⟫} := by
    rintro _ ⟨j, rfl⟩
    rcases eq_or_ne j i with rfl | hj
    exacts [Or.inl rfl, Or.inr (hn j hj)]
  rcases convexHull_min h3 h1 hy with h4 | h4
  · exact h4
  · exact absurd h4 h.not_gt

/-- A point that is nowhere higher than all points of a finite set is in its hull. -/
theorem mem_hull_of_support {S : Set ℝ³} (hS : S.Finite) {x : ℝ³} (h : ∀ n : ℝ³, ∃ y ∈ S, ⟪n, x⟫ ≤ ⟪n, y⟫) :
    x ∈ convexHull ℝ S := by
  by_contra hx
  obtain ⟨f, u, h3, h4⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) (hS.isClosed_convexHull ℝ) hx
  obtain ⟨n, hn⟩ := exists_inner f
  obtain ⟨y, hy, hxy⟩ := h n
  rw [← hn, ← hn] at hxy
  linarith [h3 _ (subset_convexHull ℝ _ hy)]

/-- The moves `t d`, `0 ≤ t ≤ 1`, keep highest vertices highest, too. -/
theorem top_smul {v d : ι → ℝ³}
    (h : ∀ i n, (∀ j, ⟪n, v j⟫ ≤ ⟪n, v i⟫) → ∀ j, ⟪n, v j + d j⟫ ≤ ⟪n, v i + d i⟫) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (i : ι) (n : ℝ³) (hn : ∀ j, ⟪n, v j⟫ ≤ ⟪n, v i⟫) (j : ι) :
    ⟪n, v j + t • d j⟫ ≤ ⟪n, v i + t • d i⟫ := by
  have h2 := h i n hn j
  have h3 := hn j
  simp only [inner_add_right, inner_smul_right] at h2 ⊢
  nlinarith

/-- With `t < 1` the solid keeps its vertices, with the same outer directions. -/
theorem strict_smul {v d : ι → ℝ³}
    (h : ∀ i n, (∀ j, ⟪n, v j⟫ ≤ ⟪n, v i⟫) → ∀ j, ⟪n, v j + d j⟫ ≤ ⟪n, v i + d i⟫) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t < 1) (i : ι) (n : ℝ³) (hn : ∀ j, j ≠ i → ⟪n, v j⟫ < ⟪n, v i⟫) (j : ι) (hj : j ≠ i) :
    ⟪n, v j + t • d j⟫ < ⟪n, v i + t • d i⟫ := by
  have h3 := hn j hj
  have h2 := h i n (fun k => by
    rcases eq_or_ne k i with rfl | hk
    · exact le_rfl
    · exact (hn k hk).le) j
  simp only [inner_add_right, inner_smul_right] at h2 ⊢
  nlinarith

variable [Fintype ι]

/-- The differences of the moved solid span twice the old one. -/
theorem hull_differences {v e : ι → ℝ³} (hs : ∀ i, ∃ j, v j = -v i ∧ e j = e i)
    (h : ∀ i n, (∀ j, ⟪n, v j⟫ ≤ ⟪n, v i⟫) → ∀ j, ⟪n, v j + e j⟫ ≤ ⟪n, v i + e i⟫) :
    convexHull ℝ ((Finset.univ.image fun i => (2 : ℝ) • v i : Finset ℝ³) : Set ℝ³) =
      convexHull ℝ {x | ∃ a ∈ Finset.univ.image fun i => v i + e i, ∃ b ∈ Finset.univ.image fun i => v i + e i,
        x = a - b} := by
  apply subset_antisymm
  · refine convexHull_mono ?_
    intro x hx
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hx
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, h1, h2⟩ := hs i
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), _, Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
    simp only [h1, h2]
    module
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    obtain ⟨k, rfl⟩ := ha
    obtain ⟨l, rfl⟩ := hb
    refine mem_hull_of_support (Finset.finite_toSet _) fun n => ?_
    have : Nonempty ι := ⟨k⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ⟪n, v i⟫
    obtain ⟨j, h1, h2⟩ := hs i
    refine ⟨(2 : ℝ) • v i, by simp, ?_⟩
    have h3 := h i n hi k
    have h4 := h j (-n) (fun m => by
      obtain ⟨m', h5, -⟩ := hs m
      have := hi m'
      simp only [h5, h1, inner_neg_left, inner_neg_right] at this ⊢
      linarith) l
    simp only [h1, h2, inner_neg_left, inner_neg_right, inner_add_right, inner_sub_right, inner_smul_right] at h3 h4 ⊢
    linarith

theorem isNopert_two_smul {v : ι → ℝ³} (h : IsNopert (Finset.univ.image v)) :
    IsNopert (Finset.univ.image fun i => (2 : ℝ) • v i) := by
  have e : ∀ (r : ℝ) (u : ι → ℝ³), (Finset.univ.image fun i => r • u i) =
      (Finset.univ.image u).image fun x => 0 + r • (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin x := by
    intro r u
    rw [Finset.image_image]
    refine Finset.image_congr fun i _ => ?_
    simp [Matrix.toLpLin_one]
  have e2 : (Finset.univ.image v) = Finset.univ.image fun i => (1 / 2 : ℝ) • ((2 : ℝ) • v i) := by
    simp [smul_smul]
  constructor
  · intro hc
    apply h.1
    rw [coplanar_iff_finrank_le_two] at hc ⊢
    refine (Submodule.finrank_mono ?_).trans hc
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    have h1 : (2 : ℝ) • v i - (2 : ℝ) • v j ∈ vectorSpan ℝ
        ((Finset.univ.image fun i => (2 : ℝ) • v i : Finset ℝ³) : Set ℝ³) :=
      vsub_mem_vectorSpan ℝ (by simp) (by simp)
    have h2 := Submodule.smul_mem _ (1 / 2 : ℝ) h1
    have h3 : (1 / 2 : ℝ) • ((2 : ℝ) • v i - (2 : ℝ) • v j) = v i -ᵥ v j := by
      rw [vsub_eq_sub]; module
    rwa [h3] at h2
  · intro hr
    apply h.2
    rw [e2, e]
    exact Noperts.isRupert_image_similarity 0 _ (by norm_num) 1 (one_mem _) _ hr

theorem isNopert_move {v e : ι → ℝ³} (hs : ∀ i, ∃ j, v j = -v i ∧ e j = e i)
    (h : ∀ i n, (∀ j, ⟪n, v j⟫ ≤ ⟪n, v i⟫) → ∀ j, ⟪n, v j + e j⟫ ≤ ⟪n, v i + e i⟫)
    (hN : IsNopert (Finset.univ.image v)) : IsNopert (Finset.univ.image fun i => v i + e i) :=
  isNopert_of_differences (hull_differences hs h) (isNopert_two_smul hN)

omit [Fintype ι] in
/-- A similar copy of a solid symmetric about the origin has a center. -/
theorem exists_center {v w : ι → ℝ³} (hs : ∀ i, ∃ j, v j = -v i) {r : ℝ} {f : ℝ³ →ᵃⁱ[ℝ] ℝ³}
    (h : range w = (fun x => r • f x) '' range v) : ∃ c : ℝ³, ∀ i, ∃ j, w i + w j = c := by
  refine ⟨(2 * r) • f 0, fun i => ?_⟩
  have h1 : w i ∈ (fun x => r • f x) '' range v := h ▸ mem_range_self i
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h1
  obtain ⟨l, hl⟩ := hs k
  have h2 : r • f (v l) ∈ range w := h ▸ ⟨_, mem_range_self l, rfl⟩
  obtain ⟨j, hj⟩ := h2
  refine ⟨j, ?_⟩
  have h3 : ∀ x, f x = f.linearIsometry x + f 0 := fun x => by
    have := f.map_vadd 0 x
    simpa using this
  rw [← hk, hj, hl]
  simp only
  rw [h3 (v k), h3 (-v k), map_neg]
  module

omit [Fintype ι] in
/-- If the moved solid has a center, the move is a translation. -/
theorem const_of_center [Finite ι] {v e : ι → ℝ³} (hv : ConvexIndependent ℝ v)
    (hs : ∀ i, ∃ j, v j = -v i ∧ e j = e i)
    (h : ∀ i n, (∀ j, j ≠ i → ⟪n, v j⟫ < ⟪n, v i⟫) → ∀ j, j ≠ i → ⟪n, v j + e j⟫ < ⟪n, v i + e i⟫)
    {c : ℝ³} (hc : ∀ i, ∃ j, (v i + e i) + (v j + e j) = c) (i : ι) : e i = (1 / 2 : ℝ) • c := by
  obtain ⟨n, hn⟩ := exists_expose hv i
  obtain ⟨i', h1, h2⟩ := hs i
  obtain ⟨j, hj⟩ := hc i
  obtain ⟨k, hk⟩ := hc i'
  -- the partner `j` of `i` is the lowest vertex, that is, `i'`
  have hlow : ∀ m, m ≠ i' → ⟪-n, v m⟫ < ⟪-n, v i'⟫ := by
    intro m hm
    obtain ⟨m', h3, -⟩ := hs m
    have hne : m' ≠ i := by
      rintro rfl
      apply hm
      apply hv.injective
      rw [h1, h3, neg_neg]
    have := hn m' hne
    simp only [h3, h1, inner_neg_left, inner_neg_right] at this ⊢
    linarith
  have hji : j = i' := by
    by_contra hne
    have h5 := h i' (-n) hlow j hne
    have h6 : ⟪n, v k + e k⟫ ≤ ⟪n, v i + e i⟫ := by
      rcases eq_or_ne k i with rfl | hki
      · exact le_rfl
      · exact (h i n hn k hki).le
    have h7 : ⟪n, v i + e i⟫ + ⟪n, v j + e j⟫ = ⟪n, c⟫ := by rw [← inner_add_right, hj]
    have h8 : ⟪n, v i' + e i'⟫ + ⟪n, v k + e k⟫ = ⟪n, c⟫ := by rw [← inner_add_right, hk]
    simp only [inner_neg_left] at h5
    linarith
  rw [← hj, hji, h1, h2]
  module

theorem _root_.MinimalityExtra.nopertWithOddMoveIsNotIsolated : NopertWithOddMoveIsNotIsolated := by
  intro ι _ v d hv hN ⟨hs, h, i₀, j₀, hd⟩ ε hε
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ i, ‖d i‖ ≤ M := by
    obtain ⟨M, hM⟩ := (finite_range fun i => ‖d i‖).bddAbove
    exact ⟨M, fun i => hM ⟨i, rfl⟩⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM i₀)
  set t : ℝ := min (1 / 2) (ε / (M + 1)) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hs' : ∀ i, ∃ j, v j = -v i ∧ t • d j = t • d i := fun i => by
    obtain ⟨j, h1, h2⟩ := hs i
    exact ⟨j, h1, by rw [h2]⟩
  refine ⟨fun i => v i + t • d i, fun i => ?_, convexIndependent_of_expose fun i => ?_,
    isNopert_move hs' (fun i n hn j => top_smul h ht0.le ht1.le i n hn j) hN, ?_⟩
  · have h1 : t * (M + 1) ≤ ε := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
    nlinarith only [ht0, ht1, h1, hM i]
  · obtain ⟨n, hn⟩ := exists_expose hv i
    exact ⟨n, fun j hj => strict_smul h ht0.le ht1 i n hn j hj⟩
  · rintro ⟨r, f, hr⟩
    obtain ⟨c, hc⟩ := exists_center (fun i => (hs i).imp fun j hj => hj.1) hr
    have h1 := const_of_center hv hs' (fun i n hn j hj => strict_smul h ht0.le ht1 i n hn j hj) hc
    apply hd
    have h2 : t • d i₀ = t • d j₀ := (h1 i₀).trans (h1 j₀).symm
    exact (smul_right_injective _ ht0.ne') h2

/-! ### Odd moves and summands -/

omit [Fintype ι] in
/-- From two summands to an odd move: for `v i = a i + b i` the point `a i - b i'`, with `i'` opposite to `i`, is the
moved vertex. -/
theorem exists_move_of_summand [Finite ι] [Nonempty ι] {v : ι → ℝ³} (hv : ConvexIndependent ℝ v) (hs : ∀ i, ∃ j, v j = -v i)
    {A B : Finset ℝ³}
    (hAB : convexHull ℝ (range v) = convexHull ℝ (A : Set ℝ³) + convexHull ℝ (B : Set ℝ³))
    (hB : ¬ ∃ c : ℝ³, ∀ x ∈ convexHull ℝ (B : Set ℝ³), c - x ∈ convexHull ℝ (B : Set ℝ³)) :
    ∃ d, IsOddMove v d := by
  have h1 : ∀ i, ∃ a ∈ convexHull ℝ (A : Set ℝ³), ∃ b ∈ convexHull ℝ (B : Set ℝ³), a + b = v i := fun i =>
    mem_add.mp (hAB ▸ subset_convexHull ℝ _ (mem_range_self i))
  choose a ha b hb hab using h1
  choose σ hσ using hs
  have hσσ : ∀ i, σ (σ i) = i := fun i => hv.injective (by rw [hσ, hσ, neg_neg])
  -- in a direction where `v i` is highest, so are `a i` and `b i`
  have hle : ∀ i n, (∀ j, ⟪n, v j⟫ ≤ ⟪n, v i⟫) → ∀ x ∈ convexHull ℝ (A : Set ℝ³),
      ∀ y ∈ convexHull ℝ (B : Set ℝ³), ⟪n, x + y⟫ ≤ ⟪n, v i⟫ := by
    intro i n hn x hx y hy
    refine inner_le_of_hull (S := range v) ?_ (hAB ▸ add_mem_add hx hy)
    rintro _ ⟨j, rfl⟩
    exact hn j
  refine ⟨fun i => -b i - b (σ i), fun i => ⟨σ i, hσ i, ?_⟩, fun i n hn j => ?_, ?_⟩
  · simp only [hσσ]; abel
  · have h2 := hle i n hn _ (ha j) _ (hb i)
    have h3 := hle (σ i) (-n) (fun k => by
      have := hn (σ k)
      simp only [hσ, inner_neg_left, inner_neg_right] at this ⊢
      linarith) _ (ha (σ i)) _ (hb (σ j))
    have h4 := hab i
    have h5 := hab j
    have h6 := hab (σ i)
    rw [← h4] at h2
    rw [← h6] at h3
    simp only [← h4, ← h5, inner_neg_left, inner_add_right, inner_sub_right, inner_neg_right] at h2 h3 ⊢
    linarith
  · by_contra hc
    push Not at hc
    apply hB
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨b i₀ + b (σ i₀), fun y hy => ?_⟩
    have h2 : ∀ i, b i + b (σ i) = b i₀ + b (σ i₀) := fun i => by
      have := hc i i₀
      have h3 : -(-b i - b (σ i)) = -(-b i₀ - b (σ i₀)) := by rw [this]
      simpa [add_comm] using h3
    have h3 : b i₀ + b (σ i₀) - y ∈ convexHull ℝ (range b) := by
      refine mem_hull_of_support (finite_range b) fun n => ?_
      have : Nonempty ι := ⟨i₀⟩
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ⟪-n, v i⟫
      refine ⟨b (σ i), mem_range_self _, ?_⟩
      have h4 := hle i (-n) hi _ (ha i) _ hy
      rw [← hab i] at h4
      rw [← h2 i]
      simp only [inner_neg_left, inner_add_right, inner_sub_right] at h4 ⊢
      linarith
    exact convexHull_min (range_subset_iff.mpr hb) (convex_convexHull ℝ _) h3

/-- From an odd move to two summands: half the moved solid and half its mirror image in the origin. -/
theorem exists_summand_of_move {v d : ι → ℝ³} (hv : ConvexIndependent ℝ v) (hd : IsOddMove v d) :
    ∃ A B : Finset ℝ³,
      convexHull ℝ (range v) = convexHull ℝ (A : Set ℝ³) + convexHull ℝ (B : Set ℝ³) ∧
      ¬ ∃ c : ℝ³, ∀ x ∈ convexHull ℝ (B : Set ℝ³), c - x ∈ convexHull ℝ (B : Set ℝ³) := by
  obtain ⟨hs, h, i₀, j₀, hne⟩ := hd
  have hsum : convexHull ℝ (range v) =
      convexHull ℝ ((Finset.univ.image fun i => (-1 / 2 : ℝ) • (v i + d i) : Finset ℝ³) : Set ℝ³) +
        convexHull ℝ ((Finset.univ.image fun i => (1 / 2 : ℝ) • (v i + d i) : Finset ℝ³) : Set ℝ³) := by
    rw [← convexHull_add]
    apply subset_antisymm
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      rintro _ ⟨i, rfl⟩
      obtain ⟨j, h1, h2⟩ := hs i
      refine subset_convexHull ℝ _ (mem_add.mpr ⟨(-1 / 2 : ℝ) • (v j + d j), by simp, (1 / 2 : ℝ) • (v i + d i), by simp, ?_⟩)
      rw [h1, h2]
      module
    · refine convexHull_min ?_ (convex_convexHull ℝ _)
      intro x hx
      obtain ⟨_, ha, _, hb, rfl⟩ := mem_add.mp hx
      simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at ha hb
      obtain ⟨k, rfl⟩ := ha
      obtain ⟨l, rfl⟩ := hb
      refine mem_hull_of_support (finite_range v) fun n => ?_
      have : Nonempty ι := ⟨k⟩
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ⟪n, v i⟫
      obtain ⟨j, h1, h2⟩ := hs i
      refine ⟨v i, mem_range_self i, ?_⟩
      have h3 := h i n hi l
      have h4 := h j (-n) (fun m => by
        obtain ⟨m', h5, -⟩ := hs m
        have := hi m'
        simp only [h5, h1, inner_neg_left, inner_neg_right] at this ⊢
        linarith) k
      simp only [h1, h2, inner_neg_left, inner_neg_right, inner_add_right, inner_smul_right] at h3 h4 ⊢
      linarith
  refine ⟨_, _, hsum, ?_⟩
  · rintro ⟨c, hc⟩
    have key : ∀ i, d i = c := by
      intro i
      obtain ⟨n, hn⟩ := exists_expose hv i
      obtain ⟨j, h1, h2⟩ := hs i
      have hP : ∀ k, (1 / 2 : ℝ) • (v k + d k) ∈
          convexHull ℝ ((Finset.univ.image fun i => (1 / 2 : ℝ) • (v i + d i) : Finset ℝ³) : Set ℝ³) := fun k =>
        subset_convexHull ℝ _ (by simp)
      have hQ : ∀ x ∈ convexHull ℝ ((Finset.univ.image fun i => (1 / 2 : ℝ) • (v i + d i) : Finset ℝ³) : Set ℝ³),
          ∀ k, ⟪n, (1 / 2 : ℝ) • (v j + d j)⟫ ≤ ⟪n, x⟫ ∧ x - (1 / 2 : ℝ) • (v k + d k) ∈ convexHull ℝ (range v) := by
        intro x hx k
        constructor
        · have h6 := inner_le_of_hull (n := -n) (a := ⟪-n, (1 / 2 : ℝ) • (v j + d j)⟫) ?_ hx
          · simpa only [inner_neg_left, neg_le_neg_iff] using h6
          · intro y hy
            simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hy
            obtain ⟨l, rfl⟩ := hy
            have h7 := h j (-n) (fun m => by
              obtain ⟨m', h5, -⟩ := hs m
              have : ⟪n, v m'⟫ ≤ ⟪n, v i⟫ := by
                rcases eq_or_ne m' i with rfl | hm
                exacts [le_rfl, (hn m' hm).le]
              simp only [h5, h1, inner_neg_left, inner_neg_right] at this ⊢
              linarith) l
            simp only [inner_smul_right]
            linarith
        · rw [hsum]
          refine mem_add.mpr ⟨(-1 / 2 : ℝ) • (v k + d k), subset_convexHull ℝ _ (by simp), x, hx, ?_⟩
          module
      have h3 := (hQ _ (hc _ (hP i)) i).1
      have h4 := eq_of_expose hn (hQ _ (hc _ (hP j)) j).2 (by
        simp only [h1, h2, inner_neg_right, inner_add_right, inner_sub_right, inner_smul_right] at h3 ⊢
        linarith)
      rw [h1, h2] at h4
      have h5 : d i = c - (c - (1 / 2 : ℝ) • (-v i + d i) - (1 / 2 : ℝ) • (-v i + d i)) + v i := by module
      rw [h5, h4]
      abel
    exact hne ((key i₀).trans (key j₀).symm)

theorem _root_.MinimalityExtra.oddMoveIffAsymmetricSummand : OddMoveIffAsymmetricSummand := by
  intro ι _ _ v hv hs
  exact ⟨fun ⟨_, hd⟩ => exists_summand_of_move hv hd, fun ⟨_, _, h1, h2⟩ => exists_move_of_summand hv hs h1 h2⟩

end MinimalityExtra.OddMove

end
