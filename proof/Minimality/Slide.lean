module

public import Minimality.EdgeView
public import Minimality.Type08Cases

@[expose] public section

/-!
# Sliding along a face circle

At an edge view `u₀` of an edge crossing, a depth tie or a horizontal double normal
of the named reduced polygon `K_v` blocks Theorem 7.3.  The addendum moves the view
along the great circle of one face `F` through the crossing: at the views
`u₀ + t e` (`e` in `F`'s plane) `F` projects onto a segment, its other vertices are
*middles* over that segment, and Proposition 8.8 with one face (`hasInwardMotion_of_chords`)
applies to the rest.  Along the circle, depths and horizontal double normals change:

* two rim corners tie only at isolated `t`, unless their difference is normal to `F`;
* by Lemma 7.4 by edges (`exists_pairDir_of_hdn`), a horizontal double normal at
  `u₀ + t e` joins two rim edges whose depth intervals meet (not `EdgesApart`) and needs
  `⟪l, u₀ + t e⟫ = 0` for one of finitely many directions `l` of that pair of edges
  (`pairDirs`: the cross product of the edges, a vertex difference made perpendicular
  to one of the edges, a vertex difference), which happens at isolated `t` unless `l`
  is normal to `F`.  Edges whose depth intervals are apart at `u₀` stay apart.

So if, for every two rim edges whose depth intervals meet at `u₀`, no direction of the
pair is normal to `F` (`NoBadNormal`; on a face circle it fails on the class H1 of the
addendum and in codimension 2), every small `t > 0` except finitely many has strict
depths and no horizontal double normal.

* `isRupert_of_chordView`: Proposition 8.8 with a unimodal rest at a view `u`, from
  determinant tests (counterclockwise), with the double-normal exclusion through
  `pairDirs`; `isRupert_of_chordView_or`, the same for either orientation
  (`0 < ρ · test`; the clockwise case is the view `−u`).
* `isRupert_of_slide`: the same eventually along `u₀ + t e`, `t → 0⁺`, with
  `NoBadNormal` in place of strict depths and of the double-normal exclusion;
  `isRupert_of_slide'`, `isRupert_of_slide''` from the tests at `u₀` (`SlideTest`: positive,
  or zero with a positive derivative along `e`; in `''` also for the rim itself, for a
  vertex that pokes out along the slide).
* Unimodality along the slide: `eventually_NWS4_slide`, `eventually_unimodal_quad_slide`
  (a 4-rim without a weak saddle at `u₀`, ties allowed), `eventually_unimodal_of_strict`
  (any rim, `StrictUnimodal` at `u₀`).
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-- **The bad directions of a pair of edges** `i`, `j` of a cycle (Lemma 7.4 by edges):
the cross product of the two edges, the components of a vertex difference (a vertex of
one edge to a vertex of the other) perpendicular to either edge, and the vertex
differences (nonzero ones).  A horizontal double normal between the two edges puts the
view on the great circle of one of them (`exists_pairDir_of_hdn`). -/
noncomputable def pairDirs {k : ℕ} [NeZero k] (x : ZMod k → ℝ³) (i j : ZMod k) : Finset ℝ³ :=
  (insert (cross (x (i + 1) - x i) (x (j + 1) - x j))
    ((({i, i + 1} : Finset (ZMod k)) ×ˢ ({j, j + 1} : Finset (ZMod k))).biUnion fun q =>
      ({perpTo (x q.2 - x q.1) (x (j + 1) - x j), perpTo (x q.1 - x q.2) (x (i + 1) - x i),
        x q.2 - x q.1} : Finset ℝ³))).filter (· ≠ 0)

theorem cross_mem_pairDirs {k : ℕ} [NeZero k] (x : ZMod k → ℝ³) (i j : ZMod k)
    (h : cross (x (i + 1) - x i) (x (j + 1) - x j) ≠ 0) :
    cross (x (i + 1) - x i) (x (j + 1) - x j) ∈ pairDirs x i j := by
  classical
  exact mem_filter.mpr ⟨mem_insert_self _ _, h⟩

theorem mem_pairDirs_of {k : ℕ} [NeZero k] (x : ZMod k → ℝ³) {i j m n : ZMod k}
    (hm : m = i ∨ m = i + 1) (hn : n = j ∨ n = j + 1) {l : ℝ³}
    (hl : l = perpTo (x n - x m) (x (j + 1) - x j) ∨ l = perpTo (x m - x n) (x (i + 1) - x i) ∨
      l = x n - x m) (h : l ≠ 0) : l ∈ pairDirs x i j := by
  classical
  refine mem_filter.mpr ⟨mem_insert_of_mem (mem_biUnion.mpr ⟨(m, n), ?_, ?_⟩), h⟩
  · simp only [mem_product, mem_insert, mem_singleton]; exact ⟨hm, hn⟩
  · simp only [mem_insert, mem_singleton]; exact hl

/-- The depths of the edge `j` lie strictly on one side of those of the edge `i` (the
depth intervals of the two edges are disjoint). -/
def EdgesApart {k : ℕ} [NeZero k] (z : ZMod k → ℝ) (i j : ZMod k) : Prop :=
  (z j < z i ∧ z j < z (i + 1) ∧ z (j + 1) < z i ∧ z (j + 1) < z (i + 1)) ∨
    (z i < z j ∧ z i < z (j + 1) ∧ z (i + 1) < z j ∧ z (i + 1) < z (j + 1))

theorem EdgesApart.smul_iff {k : ℕ} [NeZero k] {z : ZMod k → ℝ} {i j : ZMod k} {c : ℝ}
    (hc : c ≠ 0) : EdgesApart (fun m => c * z m) i j ↔ EdgesApart z i j := by
  simp only [EdgesApart]
  rcases lt_or_gt_of_ne hc with hn | hp
  · simp only [mul_lt_mul_left_of_neg hn]; tauto
  · simp only [mul_lt_mul_iff_right₀ hp]

theorem between_of_segment {a b w : ℝ³} (hw : w ∈ segment ℝ a b) :
    (a 2 ≤ w 2 ∧ w 2 ≤ b 2) ∨ (b 2 ≤ w 2 ∧ w 2 ≤ a 2) := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hw
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hα' : α = 1 - β := by linarith
  subst hα'
  rcases le_total (a 2) (b 2) with h | h
  · left; constructor <;> nlinarith [mul_nonneg hβ (sub_nonneg.mpr h)]
  · right; constructor <;> nlinarith [mul_nonneg hβ (sub_nonneg.mpr h)]

theorem not_apart_of_between {k : ℕ} [NeZero k] {z : ZMod k → ℝ} {i j : ZMod k} {w : ℝ}
    (hi : (z i ≤ w ∧ w ≤ z (i + 1)) ∨ (z (i + 1) ≤ w ∧ w ≤ z i))
    (hj : (z j ≤ w ∧ w ≤ z (j + 1)) ∨ (z (j + 1) ≤ w ∧ w ≤ z j)) : ¬ EdgesApart z i j := by
  simp only [EdgesApart]
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    (rintro (⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩) <;> linarith)

theorem perpTo_neg_left (w e : ℝ³) : perpTo (-w) e = -perpTo w e := by
  simp only [perpTo, inner_neg_left, neg_div, neg_smul, sub_neg_eq_add]; abel

theorem perpTo_smul_right (w e : ℝ³) {σ : ℝ} (hσ : σ ≠ 0) : perpTo w (σ • e) = perpTo w e := by
  simp only [perpTo, real_inner_smul_left, real_inner_smul_right, smul_smul]
  by_cases he : ⟪e, e⟫ = 0
  · rw [inner_self_eq_zero.mp he]; simp
  · congr 1; congr 1; field_simp

theorem perpTo_zero_right (w : ℝ³) : perpTo w 0 = w := by simp [perpTo]

theorem cross_smul_smul (σ τ : ℝ) (e f : ℝ³) : cross (σ • e) (τ • f) = (σ * τ) • cross e f := by
  ext m; fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply_zero, cross_apply_one,
      cross_apply_two, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- An endpoint difference on an edge is a multiple of the edge. -/
theorem edge_diff {X X' a b : ℝ³} (ha : a = X ∨ a = X') (hb : b = X ∨ b = X') :
    ∃ σ : ℝ, b - a = σ • (X' - X) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨-1, by simp⟩, ⟨0, by simp⟩]

/-- The depth along the view `u` after a rotation taking `u` to `r e_z`. -/
theorem depth_rot {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ SO3) {u : ℝ³} {r : ℝ} (hr : r ≠ 0)
    (hRu : R.toEuclideanLin u = r • ez) (y : ℝ³) : (R.toEuclideanLin y) 2 = r⁻¹ * ⟪y, u⟫ := by
  have : r * (R.toEuclideanLin y) 2 = ⟪y, u⟫ := by
    rw [← inner_ez, ← real_inner_smul_right, ← hRu, inner_toEuclideanLin_SO3 hR]
  rw [← this]; field_simp

/-- A unimodal cyclic sequence stays unimodal when negated (its unique local maximum
becomes the unique local minimum). -/
theorem IsCyclicUnimodal.neg' {k : ℕ} [NeZero k] (hk : 2 ≤ k) {z : ZMod k → ℝ}
    (hz : IsCyclicUnimodal z) : IsCyclicUnimodal (fun i => -z i) := by
  classical
  refine isCyclicUnimodal_of_localMin_unique hk _ (fun a b e => hz.1 (neg_injective e)) ?_
  intro a b h1 h2 h3 h4
  have hc := Finset.card_le_one.mp hz.2.le
  exact hc a (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor <;> linarith)
    b (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor <;> linarith)

/-- A determinant test along the slide: positive at `u₀`, or zero there with a
positive derivative along `e`. -/
theorem eventually_det3_slide {X Y u₀ e : ℝ³} {ρ : ℝ}
    (h : 0 < ρ * det3 X Y u₀ ∨ (det3 X Y u₀ = 0 ∧ 0 < ρ * det3 X Y e)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ρ * det3 X Y (u₀ + t • e) := by
  have e1 : ∀ t : ℝ, ρ * det3 X Y (u₀ + t • e) = ρ * det3 X Y u₀ + t * (ρ * det3 X Y e) := by
    intro t; rw [det3_add_smul]; ring
  simp only [e1]
  refine eventually_pos_affine ?_
  rcases h with h | ⟨h0, h1⟩
  · exact Or.inl h
  · exact Or.inr ⟨by rw [h0, mul_zero], h1⟩

/-- A determinant test along the slide, in the form used by `isRupert_of_slide'`:
positive at `u₀`, or zero there with a positive derivative along `e` (orientation
`ρ`). -/
def SlideTest (ρ : ℝ) (X Y u₀ e : ℝ³) : Prop :=
  0 < ρ * det3 X Y u₀ ∨ (det3 X Y u₀ = 0 ∧ 0 < ρ * det3 X Y e)

theorem eventually_forall_cycle {k : ℕ} [NeZero k] {P : ZMod k → ZMod k → ℝ → Prop}
    (h : ∀ i j, j ≠ i → j ≠ i + 1 → ∀ᶠ t in 𝓝[>] (0 : ℝ), P i j t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, j ≠ i → j ≠ i + 1 → P i j t := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h1 : j ≠ i
  · by_cases h2 : j ≠ i + 1
    · filter_upwards [h i j h1 h2] with t ht _ _ using ht
    · filter_upwards with t _ h2' using absurd h2' h2
  · filter_upwards with t h1' using absurd h1' h1

/-- **Strictly unimodal**: neighbouring values differ and there is exactly one local
maximum.  This is an open condition on the values. -/
def StrictUnimodal {k : ℕ} [NeZero k] (z : ZMod k → ℝ) : Prop :=
  (∀ i, z i ≠ z (i + 1)) ∧ (univ.filter fun i => z (i - 1) < z i ∧ z (i + 1) < z i).card = 1

/-- A rim whose depths at `u₀` are strictly unimodal has unimodal distinct depths at the
views `u₀ + t e` for small `t > 0`. -/
theorem eventually_unimodal_of_strict {k : ℕ} [NeZero k] (x : ZMod k → ℝ³) (u₀ e : ℝ³)
    (h : StrictUnimodal (fun i => ⟪x i, u₀⟫)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (fun i => ⟪x i, u₀ + t • e⟫) →
      IsCyclicUnimodal (fun i => ⟪x i, u₀ + t • e⟫) := by
  classical
  obtain ⟨hne, hcard⟩ := h
  have hlin : ∀ (i j : ZMod k) (t : ℝ), ⟪x i, u₀ + t • e⟫ - ⟪x j, u₀ + t • e⟫ =
      (⟪x i, u₀⟫ - ⟪x j, u₀⟫) + t * (⟪x i, e⟫ - ⟪x j, e⟫) := by
    intro i j t; simp only [inner_add_right, real_inner_smul_right]; ring
  have hsign : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : ZMod k,
      (⟪x i, u₀⟫ < ⟪x (i + 1), u₀⟫ ↔ ⟪x i, u₀ + t • e⟫ < ⟪x (i + 1), u₀ + t • e⟫) ∧
      (⟪x (i + 1), u₀⟫ < ⟪x i, u₀⟫ ↔ ⟪x (i + 1), u₀ + t • e⟫ < ⟪x i, u₀ + t • e⟫) := by
    refine eventually_all.mpr fun i => ?_
    rcases lt_or_gt_of_ne (hne i) with h1 | h1
    · filter_upwards [eventually_pos_affine (A := ⟪x (i + 1), u₀⟫ - ⟪x i, u₀⟫)
        (B := ⟪x (i + 1), e⟫ - ⟪x i, e⟫) (Or.inl (by linarith))] with t ht
      have := hlin (i + 1) i t
      constructor
      · exact ⟨fun _ => by linarith, fun _ => h1⟩
      · exact ⟨fun h2 => absurd h2 (not_lt.mpr h1.le), fun h2 => by linarith⟩
    · filter_upwards [eventually_pos_affine (A := ⟪x i, u₀⟫ - ⟪x (i + 1), u₀⟫)
        (B := ⟪x i, e⟫ - ⟪x (i + 1), e⟫) (Or.inl (by linarith))] with t ht
      have := hlin i (i + 1) t
      constructor
      · exact ⟨fun h2 => absurd h2 (not_lt.mpr h1.le), fun h2 => by linarith⟩
      · exact ⟨fun _ => by linarith, fun _ => h1⟩
  filter_upwards [hsign] with t ht hinj
  refine ⟨hinj, ?_⟩
  show (univ.filter fun i => ⟪x (i - 1), u₀ + t • e⟫ < ⟪x i, u₀ + t • e⟫ ∧
    ⟪x (i + 1), u₀ + t • e⟫ < ⟪x i, u₀ + t • e⟫).card = 1
  have hfe : (univ.filter fun i => ⟪x (i - 1), u₀ + t • e⟫ < ⟪x i, u₀ + t • e⟫ ∧
      ⟪x (i + 1), u₀ + t • e⟫ < ⟪x i, u₀ + t • e⟫) =
      (univ.filter fun i => ⟪x (i - 1), u₀⟫ < ⟪x i, u₀⟫ ∧ ⟪x (i + 1), u₀⟫ < ⟪x i, u₀⟫) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    have e1 := (ht (i - 1)).1
    have e2 := (ht i).2
    rw [sub_add_cancel] at e1
    rw [e1, e2]
  rw [hfe]; exact hcard

end Minimality

end
