module

public import MinimalityExtra.ViewsAlongAHubFace

/-!
# Four views of a tetrahedron with three caps, with two free coefficients

Proofs of `TricappedWithHubBetweenACornerAndACapIsLocallyRupert`, `TricappedWithLevelOfACornerIsLocallyRupert`, `TricappedWithFourFallingHeightsIsLocallyRupert` and `TricappedWithLevelOfACapIsLocallyRupert`. The notation is that of `MinimalityExtra.HubInFront` and `MinimalityExtra.ViewsAlongAHubFace`:
The numbers of the caps are `d` and `b`, and the view is `ray x y z = y m - l + z w`, where `l`, `m`, `w` are the vectors from the hub to `1`, `2`, `3`.

* `face_signs`: The signs of all ten faces in this view. `side_of_signs`: A side of the outline.
* `exists_tilt_ray`: A small tilt that makes some comparisons of heights strict. `exists_dir`: The directions for it. `ev_height`: The heights along a segment of views.
* `sum_pos`: If the faces `036` and `024` are on certain sides, then the base is visible, or the solid is locally Rupert.
* For each of the first three views: `..Cell` are the conditions for the outline, `.._strict` is the theorem with strict inequalities, `.._weak` allows equal heights, and `.._closed` allows views that are parallel to a face.
* `cap_level`: The fourth view, from `ThreeHeightsOfAHexagon` and the renumbering `swap`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.FourViews

open Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewsAlongAHubFace

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g : ℝ³} {y z : ℝ}

/-! ### Faces and tilts -/

/-- The face `t` is visible along `u` if `s` is positive, and hidden if `s` is negative. -/
def Sign (x : Fin 7 → ℝ³) (u : ℝ³) (t : Finset (Fin 7)) (s : ℝ) : Prop := ∃ m, IsOuterNormal x t m ∧ ∃ K : ℝ, 0 < K ∧ ⟪m, u⟫ = K * s

/-- The signs of the ten faces in the view `ray x y z`. -/
theorem face_signs (hS : Solid x) (F : Frame x d b e f g) (y z : ℝ) :
    (Sign x (ray x y z) {1, 2, 3} (y + z - 1) ∧ Sign x (ray x y z) {0, 3, 5} (b 1 2 - d 1 * y) ∧ Sign x (ray x y z) {0, 2, 5} (b 1 3 - d 1 * z) ∧
      Sign x (ray x y z) {0, 3, 6} (d 2 - b 2 1 * y) ∧ Sign x (ray x y z) {0, 1, 6} (-(d 2 * z + b 2 3 * y))) ∧
    Sign x (ray x y z) {0, 2, 4} (d 3 - b 3 1 * z) ∧ Sign x (ray x y z) {0, 1, 4} (-(d 3 * y + b 3 2 * z)) ∧ Sign x (ray x y z) {2, 3, 5} (d 1 * (y + z - 1) + 1) ∧
      Sign x (ray x y z) {1, 3, 6} (d 2 * (y + z - 1) - y) ∧ Sign x (ray x y z) {1, 2, 4} (d 3 * (y + z - 1) - z) := by
  obtain ⟨ce, cf, cg⟩ := coords F y z
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := F.signs
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  on_goal 1 => obtain ⟨m, n⟩ := hS {1, 2, 3} (by decide); obtain ⟨K, K0, k⟩ := s1 _ n
  on_goal 2 => obtain ⟨m, n⟩ := hS {0, 3, 5} (by decide); obtain ⟨K, K0, k⟩ := s2 _ n
  on_goal 3 => obtain ⟨m, n⟩ := hS {0, 2, 5} (by decide); obtain ⟨K, K0, k⟩ := s3 _ n
  on_goal 4 => obtain ⟨m, n⟩ := hS {0, 3, 6} (by decide); obtain ⟨K, K0, k⟩ := s4 _ n
  on_goal 5 => obtain ⟨m, n⟩ := hS {0, 1, 6} (by decide); obtain ⟨K, K0, k⟩ := s5 _ n
  on_goal 6 => obtain ⟨m, n⟩ := hS {0, 2, 4} (by decide); obtain ⟨K, K0, k⟩ := s6 _ n
  on_goal 7 => obtain ⟨m, n⟩ := hS {0, 1, 4} (by decide); obtain ⟨K, K0, k⟩ := s7 _ n
  on_goal 8 => obtain ⟨m, n⟩ := hS {2, 3, 5} (by decide); obtain ⟨K, K0, k⟩ := s8 _ n
  on_goal 9 => obtain ⟨m, n⟩ := hS {1, 3, 6} (by decide); obtain ⟨K, K0, k⟩ := s9 _ n
  on_goal 10 => obtain ⟨m, n⟩ := hS {1, 2, 4} (by decide); obtain ⟨K, K0, k⟩ := s10 _ n
  all_goals
    refine ⟨m, n, K, K0, ?_⟩
    rw [k]; simp only [E2, ce, cf, cg]; ring

/-- An edge between a visible and a hidden face is a side of the outline. -/
theorem side_of_signs {u : ℝ³} {t t' : Finset (Fin 7)} {s s' : ℝ} (h : Sign x u t s) (h' : Sign x u t' s') (p : 0 < s) (p' : s' < 0) (a c : Fin 7)
    (hac : a ∈ t ∧ c ∈ t ∧ a ∈ t' ∧ c ∈ t' ∧ ∀ j ∈ t, j ∈ t' → j = a ∨ j = c := by decide) : Side x u a c := by
  obtain ⟨m, n, K, K0, k⟩ := h
  obtain ⟨m', n', K', K0', k'⟩ := h'
  exact side n n' (by rw [k]; exact mul_pos K0 p) (by rw [k']; exact mul_neg_of_pos_of_neg K0' p') a c hac

/-- **A tilt.** A few comparisons of heights are true, some perhaps with equality. If they are strict for the direction `t`, then a small tilt toward `t` makes all of them strict, and the view stays in a given open set. -/
theorem exists_tilt_ray (F : Frame x d b e f g) {O : Set (ℝ × ℝ)} (hO : IsOpen O) (h : (y, z) ∈ O) (t : ℝ³) :
    ∃ y' z', (y', z') ∈ O ∧ ∀ a : ℝ³, 0 ≤ ⟪a, ray x y z⟫ → 0 < ⟪a, t⟫ → 0 < ⟪a, ray x y' z'⟫ := by
  have c : ContinuousAt (fun ε : ℝ => ((y + ε * ⟪f, t⟫) / (1 - ε * ⟪e, t⟫), (z + ε * ⟪g, t⟫) / (1 - ε * ⟪e, t⟫))) 0 := by
    refine ContinuousAt.prodMk ?_ ?_ <;> exact ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have k : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ((y + ε * ⟪f, t⟫) / (1 - ε * ⟪e, t⟫), (z + ε * ⟪g, t⟫) / (1 - ε * ⟪e, t⟫)) ∈ O :=
    (c.tendsto.mono_left nhdsWithin_le_nhds).eventually (hO.mem_nhds (by simpa using h))
  obtain ⟨ε, k1, k2, e0⟩ := (k.and ((ev0 (f := fun ε => 1 - ε * ⟪e, t⟫) (by fun_prop) (by simp)).and self_mem_nhdsWithin)).exists
  replace e0 : 0 < ε := e0
  refine ⟨_, _, k1, fun a h1 h2 => ?_⟩
  refine pos_of_mul_pos_right (a := 1 - ε * ⟪e, t⟫) ?_ k2.le
  have E := F.inner_eq a t
  have e1 : (1 - ε * ⟪e, t⟫) * ⟪a, ray x ((y + ε * ⟪f, t⟫) / (1 - ε * ⟪e, t⟫)) ((z + ε * ⟪g, t⟫) / (1 - ε * ⟪e, t⟫))⟫ = ⟪a, ray x y z⟫ + ε * ⟪a, t⟫ := by
    rw [inner_ray, inner_ray, E]; field_simp; ring
  rw [e1]; linarith [mul_pos e0 h2]

/-- The vector with given products with the edges at the hub. -/
theorem exists_dir (F : Frame x d b e f g) (P Q R : ℝ) : ∃ t : ℝ³, ⟪x 1 - x 0, t⟫ = P ∧ ⟪x 2 - x 0, t⟫ = Q ∧ ⟪x 3 - x 0, t⟫ = R := by
  refine ⟨P • e + Q • f + R • g, ?_, ?_, ?_⟩ <;> rw [real_inner_comm] <;> simp only [inner_add_left, real_inner_smul_left, F.e1, F.e2, F.e3, F.f1, F.f2, F.f3, F.g1, F.g2, F.g3] <;> ring

theorem split (a c : Fin 7) (m : ℝ³) : ⟪x a - x c, m⟫ = ⟪x a - x 0, m⟫ - ⟪x c - x 0, m⟫ := by rw [← inner_sub_left]; congr 1; abel

theorem height_lt {u : ℝ³} {a c : Fin 7} (h : 0 < ⟪x c - x a, u⟫) : ⟪x a, u⟫ < ⟪x c, u⟫ := by rw [inner_sub_left] at h; linarith

/-- A positive combination of a view in the closed region and a strict one. -/
theorem mix_pos {p q ε : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (e0 : 0 < ε) (e1 : ε < 1) : 0 < (1 - ε) * p + ε * q := by
  have := mul_nonneg (sub_pos.2 e1).le hp
  have := mul_pos e0 hq
  linarith

/-- The heights are continuous on a segment. -/
theorem ev_height {y z y' z' : ℝ} {a : ℝ³} (h : 0 < ⟪a, ray x y z⟫) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ⟪a, ray x ((1 - ε) * y + ε * y') ((1 - ε) * z + ε * z')⟫ :=
  ev0 (f := fun ε => ⟪a, ray x ((1 - ε) * y + ε * y') ((1 - ε) * z + ε * z')⟫) (by simp only [inner_ray]; fun_prop) (by simpa using h)

/-- In the plane of the base, the views in the plane of `036` and of `024` are in this order, if the solid is not locally Rupert. -/
theorem sum_pos (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h1 : d 2 < b 2 1 * y) (h2 : d 3 < b 3 1 * z) : 1 < y + z := by
  have h := folds F.T.rot hS.injective hN
  rw [← div_lt_iff₀' F.T.cj.b0] at h1
  rw [← div_lt_iff₀' F.T.ck.b0] at h2
  linarith

/-! ### The hub between a corner and a cap -/

/-- All conditions on the view for the outline `1 2 0 6 3`. -/
structure HubCell (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (y z : ℝ) : Prop where
  s : 0 < y + z - 1
  h036 : 0 < d 2 - b 2 1 * y
  h024 : 0 < b 3 1 * z - d 3
  h025 : 0 < b 1 3 - d 1 * z
  h136 : 0 < y - d 2 * (y + z - 1)
  h124 : 0 < z - d 3 * (y + z - 1)

/-- The outline `1 2 0 6 3`. -/
theorem hub_outline (hS : Solid x) (F : Frame x d b e f g) (C : HubCell d b y z) : HasOutline x (ray x y z) ![1, 2, 0, 6, 3] := by
  obtain ⟨⟨s123, -, s025, s036, s016⟩, s024, -, -, s136, s124⟩ := face_signs hS F y z
  have y0 : 0 < y := by linarith [mul_pos F.T.cj.d0 C.s, C.h136]
  have z0 : 0 < z := pos_of_mul_pos_right (by linarith [C.h024, F.T.ck.d0]) F.T.ck.b0.le
  have k := add_pos (mul_pos F.T.cj.d0 z0) (mul_pos F.T.cj.b1 y0)
  refine ⟨ray_ne F y z, fun l => ?_⟩
  fin_cases l
  exacts [side_of_signs s123 s124 C.s (by linarith [C.h124]) 1 2, side_of_signs s025 s024 C.h025 (by linarith [C.h024]) 2 0, side_of_signs s036 s016 C.h036 (by linarith) 0 6,
    side_of_signs s036 s136 C.h036 (by linarith [C.h136]) 6 3, side_of_signs s123 s136 C.s (by linarith [C.h136]) 3 1]

/-- **Unimodal.** The heights rise from `2` to `0` and `6`, and from `1` to `3`. -/
theorem hub_strict (hS : Solid x) (F : Frame x d b e f g) (C : HubCell d b y z) (h1 : 0 < ⟪x 0 - x 2, ray x y z⟫) (h2 : 0 < ⟪x 6 - x 0, ray x y z⟫) (h3 : 0 < ⟪x 3 - x 1, ray x y z⟫) :
    IsLocallyRupert (univ.image x) := by
  refine LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) (hub_outline hS F C) 3 fun l l1 l2 => ?_
  fin_cases l
  exacts [Or.inl (height_lt h3), Or.inr (height_lt h1), Or.inr (height_lt h2), absurd rfl l1, absurd rfl l2]

theorem isOpen_hubCell : IsOpen {p : ℝ × ℝ | HubCell d b p.1 p.2} := by
  have h : {p : ℝ × ℝ | HubCell d b p.1 p.2} = {p | 0 < p.1 + p.2 - 1} ∩ ({p | 0 < d 2 - b 2 1 * p.1} ∩ ({p | 0 < b 3 1 * p.2 - d 3} ∩ ({p | 0 < b 1 3 - d 1 * p.2} ∩
      ({p | 0 < p.1 - d 2 * (p.1 + p.2 - 1)} ∩ {p | 0 < p.2 - d 3 * (p.1 + p.2 - 1)})))) := by
    ext p; exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
  rw [h]
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

/-- Equal heights are allowed. In the direction of the tilt, `2` is lower than the hub, and `3` is higher than `1`. -/
theorem hub_weak (hS : Solid x) (F : Frame x d b e f g) (C : HubCell d b y z) (h1 : 0 ≤ ⟪x 0 - x 2, ray x y z⟫) (h2 : 0 ≤ ⟪x 6 - x 0, ray x y z⟫) (h3 : 0 ≤ ⟪x 3 - x 1, ray x y z⟫) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨t, t1, t2, t3⟩ := exists_dir F 0 (-1) 1
  obtain ⟨y', z', C', H⟩ := exists_tilt_ray F isOpen_hubCell C t
  refine hub_strict hS F C' (H _ h1 ?_) (H _ h2 ?_) (H _ h3 ?_)
  · rw [split, t2]; simp
  · refine pos_of_mul_pos_right (a := D d b 2 1 3) ?_ F.T.cj.D0.le
    rw [real_inner_comm, F.T.cj.inner, real_inner_comm, t2, real_inner_comm, t1, real_inner_comm, t3]
    linarith [F.T.cj.d0, F.T.cj.b1]
  · rw [split, t3, t1]; norm_num

/-- The region of these views is not empty, if the solid is not locally Rupert. -/
theorem exists_hubCell (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h : d 3 < b 3 1) : ∃ y z, HubCell d b y z := by
  have d1 := F.T.ci.d0
  have b31 := F.T.ck.b0
  have b21 := F.T.cj.b0
  have hf := folds F.T.rot hS.injective hN
  obtain ⟨z, z1, z2⟩ := exists_between (show d 3 / b 3 1 < min 1 (b 1 3 / d 1) by
    rw [lt_min_iff, div_lt_one b31, div_lt_div_iff₀ b31 d1]; exact ⟨h, by linarith [F.T.ik]⟩)
  obtain ⟨z2, z3⟩ := lt_min_iff.1 z2
  have z0 : 0 < z := (div_pos F.T.ck.d0 b31).trans z1
  have k : 1 - z < d 2 / b 2 1 := by linarith
  rw [div_lt_iff₀ b31] at z1
  rw [lt_div_iff₀ d1] at z3
  rw [lt_div_iff₀ b21] at k
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, e0, e1, e2, e3⟩ := (pos.and ((ev0 (f := fun ε => d 2 - b 2 1 * (1 - z + ε)) (by fun_prop) (by simp only [add_zero]; linarith)).and
    ((ev0 (f := fun ε => 1 - z + ε - d 2 * ε) (by fun_prop) (by simpa using z2)).and (ev0 (f := fun ε => z - d 3 * ε) (by fun_prop) (by simpa using z0))))).exists
  have e : 1 - z + ε + z - 1 = ε := by ring
  exact ⟨1 - z + ε, z, by rw [e]; exact e0, e1, by linarith, by linarith, by rw [e]; exact e2, by rw [e]; exact e3⟩

/-- The view may be parallel to some of the faces. We move it a little toward a view in the region. -/
theorem hub_closed (hS : Solid x) (F : Frame x d b e f g) (h : d 3 < b 3 1) (c1 : 1 ≤ y + z) (c2 : b 2 1 * y ≤ d 2) (c3 : d 3 ≤ b 3 1 * z) (c4 : d 1 * z ≤ b 1 3)
    (c5 : d 2 * (y + z - 1) ≤ y) (c6 : d 3 * (y + z - 1) ≤ z) (h1 : 0 < ⟪x 0 - x 2, ray x y z⟫) (h2 : 0 < ⟪x 6 - x 0, ray x y z⟫) (h3 : 0 < ⟪x 3 - x 1, ray x y z⟫) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨y', z', C⟩ := exists_hubCell hS F hN h
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, ⟨e0, e1⟩, k1, k2, k3⟩ := ((pos.and (ev0 (f := fun ε => 1 - ε) (by fun_prop) (by simp))).and
    ((ev_height (y' := y') (z' := z') h1).and ((ev_height (y' := y') (z' := z') h2).and (ev_height (y' := y') (z' := z') h3)))).exists
  replace e1 := sub_pos.1 e1
  refine hN (hub_strict hS F ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ k1 k2 k3)
  · linarith [mix_pos (sub_nonneg.2 c1) C.s e0 e1]
  · linarith [mix_pos (sub_nonneg.2 c2) C.h036 e0 e1]
  · linarith [mix_pos (sub_nonneg.2 c3) C.h024 e0 e1]
  · linarith [mix_pos (sub_nonneg.2 c4) C.h025 e0 e1]
  · linarith [mix_pos (sub_nonneg.2 c5) C.h136 e0 e1]
  · linarith [mix_pos (sub_nonneg.2 c6) C.h124 e0 e1]

/-! ### The level of a corner -/

/-- All conditions on the view for the level line of `3`. -/
structure LevelCell (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (y z : ℝ) : Prop where
  h035 : 0 < d 1 * y - b 1 2
  h124 : 0 < d 3 * (y + z - 1) - z
  h136 : 0 < y - d 2 * (y + z - 1)
  h024 : 0 < b 3 1 * z - d 3
  h025 : 0 < b 1 3 - d 1 * z
  h1 : 0 < 1 - z
  far : 0 < 1 + b 1 2 - d 1 * (1 - z)

/-- **The level line.** This is `ViewsAlongAHubFace.level`. -/
theorem level_strict (hS : Solid x) (F : Frame x d b e f g) (C : LevelCell d b y z) (h1 : 0 < ⟪x 1 - x 3, ray x y z⟫) (h2 : 0 < ⟪x 2 - x 3, ray x y z⟫) (h4 : 0 < ⟪x 4 - x 3, ray x y z⟫)
    (h0 : 0 < ⟪x 3 - x 0, ray x y z⟫) (h5 : 0 < ⟪x 3 - x 5, ray x y z⟫) : IsLocallyRupert (univ.image x) := by
  rw [split] at h1 h2 h4 h5
  exact ViewsAlongAHubFace.level hS F ⟨by linarith [C.h035], by linarith [C.h124], by linarith [C.h136], by linarith [C.h024]⟩ (by linarith [C.h025]) (by linarith [C.h1])
    (by simp only [D]; linarith [C.far]) (by linarith) (by linarith) (by linarith) h0 (by linarith)

theorem isOpen_levelCell : IsOpen {p : ℝ × ℝ | LevelCell d b p.1 p.2} := by
  have h : {p : ℝ × ℝ | LevelCell d b p.1 p.2} = {p | 0 < d 1 * p.1 - b 1 2} ∩ ({p | 0 < d 3 * (p.1 + p.2 - 1) - p.2} ∩ ({p | 0 < p.1 - d 2 * (p.1 + p.2 - 1)} ∩ ({p | 0 < b 3 1 * p.2 - d 3} ∩
      ({p | 0 < b 1 3 - d 1 * p.2} ∩ ({p | 0 < 1 - p.2} ∩ {p | 0 < 1 + b 1 2 - d 1 * (1 - p.2)}))))) := by
    ext p; exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩
  rw [h]
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

/-- Equal heights are allowed. -/
theorem level_weak (hS : Solid x) (F : Frame x d b e f g) (C : LevelCell d b y z) (h1 : 0 ≤ ⟪x 1 - x 3, ray x y z⟫) (h2 : 0 ≤ ⟪x 2 - x 3, ray x y z⟫) (h4 : 0 ≤ ⟪x 4 - x 3, ray x y z⟫)
    (h0 : 0 ≤ ⟪x 3 - x 0, ray x y z⟫) (h5 : 0 ≤ ⟪x 3 - x 5, ray x y z⟫) : IsLocallyRupert (univ.image x) := by
  have d1 := F.T.ci.d0
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨δ, p0, p1, p2⟩ := (pos.and ((ev0 (f := fun δ => b 3 1 - δ) (by fun_prop) (by simpa using F.T.ck.b0)).and
    (ev0 (f := fun δ => d 1 - b 1 2 * δ) (by fun_prop) (by simpa using d1)))).exists
  obtain ⟨t, t1, t2, t3⟩ := exists_dir F (1 + δ) (2 * δ) δ
  obtain ⟨k4, k5⟩ := caps F t
  rw [t1, t2, t3] at k4 k5
  obtain ⟨y', z', C', H⟩ := exists_tilt_ray F isOpen_levelCell C t
  refine level_strict hS F C' (H _ h1 ?_) (H _ h2 ?_) (H _ h4 ?_) (H _ h0 (by rw [t3]; exact p0)) (H _ h5 ?_)
  · rw [split, t1, t3]; linarith
  · rw [split, t2, t3]; linarith
  · refine pos_of_mul_pos_right (a := D d b 3 1 2) ?_ F.T.ck.D0.le
    rw [split, t3, k4]; linarith [mul_pos F.T.ck.b1 p0]
  · refine pos_of_mul_pos_right (a := D d b 1 2 3) ?_ F.T.ci.D0.le
    rw [split, t3, k5]; linarith

/-- The view may be parallel to some of the faces. We increase `y` and decrease `z` by the same amount. -/
theorem level_closed (hS : Solid x) (F : Frame x d b e f g) (c0 : d 3 < b 3 1 * z) (c1 : d 1 * (1 - z) < 1 + b 1 2) (c2 : b 1 2 ≤ d 1 * y) (c3 : z ≤ d 3 * (y + z - 1)) (c4 : d 2 * (y + z - 1) ≤ y)
    (c5 : d 1 * z ≤ b 1 3) (c6 : z ≤ 1) (h1 : 0 < ⟪x 1 - x 3, ray x y z⟫) (h2 : 0 < ⟪x 2 - x 3, ray x y z⟫) (h4 : 0 < ⟪x 4 - x 3, ray x y z⟫)
    (h0 : 0 < ⟪x 3 - x 0, ray x y z⟫) (h5 : 0 < ⟪x 3 - x 5, ray x y z⟫) : IsLocallyRupert (univ.image x) := by
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, ⟨e0, e1, e2⟩, ⟨k1, k2⟩, k3, k4, k5⟩ := ((pos.and ((ev0 (f := fun ε => b 3 1 * ((1 - ε) * z + ε * (z - 1)) - d 3) (by fun_prop) (by simpa using c0)).and
    (ev0 (f := fun ε => 1 + b 1 2 - d 1 * (1 - ((1 - ε) * z + ε * (z - 1)))) (by fun_prop) (by simpa using c1)))).and
    (((ev_height (y' := y + 1) (z' := z - 1) h1).and (ev_height (y' := y + 1) (z' := z - 1) h2)).and
      ((ev_height (y' := y + 1) (z' := z - 1) h4).and ((ev_height (y' := y + 1) (z' := z - 1) h0).and (ev_height (y' := y + 1) (z' := z - 1) h5))))).exists
  have q := mul_pos F.T.ci.d0 e0
  exact level_strict hS F ⟨by linarith, by linarith, by linarith, e1, by linarith, by linarith, e2⟩ k1 k2 k3 k4 k5

/-! ### Four falling heights -/

/-- The conditions on the view for the outline `2 1 3 5 0`, except that the base is visible. -/
structure FallCell (d : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (y z : ℝ) : Prop where
  h035 : 0 < d 1 * y - b 1 2
  h024 : 0 < b 3 1 * z - d 3
  h025 : 0 < b 1 3 - d 1 * z
  h136 : 0 < y - d 2 * (y + z - 1)
  h124 : 0 < z - d 3 * (y + z - 1)

/-- The outline `2 1 3 5 0`. -/
theorem fall_outline (hS : Solid x) (F : Frame x d b e f g) (C : FallCell d b y z) (s : 0 < y + z - 1) : HasOutline x (ray x y z) ![2, 1, 3, 5, 0] := by
  obtain ⟨⟨s123, s035, s025, -, -⟩, s024, -, s235, s136, s124⟩ := face_signs hS F y z
  have k := mul_pos F.T.ci.d0 s
  refine ⟨ray_ne F y z, fun l => ?_⟩
  fin_cases l
  exacts [side_of_signs s123 s124 s (by linarith [C.h124]) 2 1, side_of_signs s123 s136 s (by linarith [C.h136]) 1 3, side_of_signs s235 s035 (by linarith) (by linarith [C.h035]) 3 5,
    side_of_signs s025 s035 C.h025 (by linarith [C.h035]) 5 0, side_of_signs s025 s024 C.h025 (by linarith [C.h024]) 0 2]

/-- **Unimodal.** Only `2` and the hub can be peaks. -/
theorem fall_strict (hS : Solid x) (F : Frame x d b e f g) (C : FallCell d b y z) (h1 : 0 < ⟪x 2 - x 1, ray x y z⟫) (h2 : 0 < ⟪x 1 - x 3, ray x y z⟫) (h3 : 0 < ⟪x 3 - x 5, ray x y z⟫) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  have s : 1 < y + z := sum_pos hS F hN (by
    refine lt_of_mul_lt_mul_left (a := d 1) ?_ F.T.ci.d0.le
    have := mul_pos F.T.cj.b0 C.h035
    linarith [F.T.ij]) (by linarith [C.h024])
  refine hN (LeverPentagon.locallyRupert_of_outline (k := 4) (by norm_num) (by decide) (fall_outline hS F C (by linarith)) 4 fun l l1 l2 => ?_)
  fin_cases l
  exacts [absurd rfl l2, Or.inl (height_lt h1), Or.inl (height_lt h2), Or.inl (height_lt h3), absurd rfl l1]

theorem isOpen_fallCell : IsOpen {p : ℝ × ℝ | FallCell d b p.1 p.2} := by
  have h : {p : ℝ × ℝ | FallCell d b p.1 p.2} = {p | 0 < d 1 * p.1 - b 1 2} ∩ ({p | 0 < b 3 1 * p.2 - d 3} ∩ ({p | 0 < b 1 3 - d 1 * p.2} ∩
      ({p | 0 < p.1 - d 2 * (p.1 + p.2 - 1)} ∩ {p | 0 < p.2 - d 3 * (p.1 + p.2 - 1)}))) := by
    ext p; exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩
  rw [h]
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

theorem fall_weak (hS : Solid x) (F : Frame x d b e f g) (C : FallCell d b y z) (h1 : 0 ≤ ⟪x 2 - x 1, ray x y z⟫) (h2 : 0 ≤ ⟪x 1 - x 3, ray x y z⟫) (h3 : 0 ≤ ⟪x 3 - x 5, ray x y z⟫) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨t, t1, t2, t3⟩ := exists_dir F (2 * b 1 2 + 1) (2 * b 1 2 + 2) (2 * b 1 2)
  have k5 := (caps F t).2
  rw [t1, t2, t3] at k5
  obtain ⟨y', z', C', H⟩ := exists_tilt_ray F isOpen_fallCell C t
  refine fall_strict hS F C' (H _ h1 ?_) (H _ h2 ?_) (H _ h3 ?_)
  · rw [split, t2, t1]; linarith
  · rw [split, t1, t3]; linarith
  · refine pos_of_mul_pos_right (a := D d b 1 2 3) ?_ F.T.ci.D0.le
    rw [split, t3, k5]; linarith [F.T.ci.d0]

/-- The view may be parallel to some of the faces. We tilt it toward the edge from the hub to `1`. -/
theorem fall_closed (hS : Solid x) (F : Frame x d b e f g) (c1 : b 1 2 < d 1 * y) (c2 : d 3 < b 3 1 * z) (c3 : d 1 * z ≤ b 1 3) (c4 : d 2 * (y + z - 1) ≤ y) (c5 : d 3 * (y + z - 1) ≤ z)
    (h1 : 0 < ⟪x 2 - x 1, ray x y z⟫) (h2 : 0 < ⟪x 1 - x 3, ray x y z⟫) (h3 : 0 < ⟪x 3 - x 5, ray x y z⟫) : IsLocallyRupert (univ.image x) := by
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, ⟨e0, e1⟩, ⟨e2, e3⟩, k1, k2, k3⟩ := ((pos.and (ev0 (f := fun ε => 1 - ε) (by fun_prop) (by simp))).and
    (((ev0 (f := fun ε => d 1 * ((1 - ε) * y + ε * 0) - b 1 2) (by fun_prop) (by simpa using c1)).and (ev0 (f := fun ε => b 3 1 * ((1 - ε) * z + ε * 0) - d 3) (by fun_prop) (by simpa using c2))).and
    ((ev_height (y' := 0) (z' := 0) h1).and ((ev_height (y' := 0) (z' := 0) h2).and (ev_height (y' := 0) (z' := 0) h3))))).exists
  replace e1 := sub_pos.1 e1
  refine fall_strict hS F ⟨e2, e3, ?_, ?_, ?_⟩ k1 k2 k3
  · linarith [mix_pos (sub_nonneg.2 c3) F.T.ci.b1 e0 e1]
  · linarith [mix_pos (sub_nonneg.2 c4) F.T.cj.d0 e0 e1]
  · linarith [mix_pos (sub_nonneg.2 c5) F.T.ck.d0 e0 e1]

/-! ### The level of a cap -/

/-- The renumbering that exchanges `2` with `3` and `4` with `6`. -/
def swap : Fin 7 → Fin 7 := ![0, 1, 3, 2, 6, 5, 4]

theorem shows_swap {t : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x (t.image swap) m) : IsOuterNormal (x ∘ swap) t m := by
  have inv : ∀ l, swap (swap l) = l := by decide
  intro i hi j
  obtain ⟨h1, h2⟩ := h (swap i) (mem_image_of_mem _ hi) (swap j)
  refine ⟨fun hj => h1 (mem_image_of_mem _ hj), fun hj => h2 fun hj' => hj ?_⟩
  obtain ⟨l, hl, e⟩ := mem_image.1 hj'
  rwa [← inv j, ← e, inv]

theorem image_swap : univ.image (x ∘ swap) = univ.image x := by
  have inv : ∀ l, swap (swap l) = l := by decide
  ext v
  simp only [mem_image, mem_univ, true_and, Function.comp]
  exact ⟨fun ⟨l, h⟩ => ⟨_, h⟩, fun ⟨l, h⟩ => ⟨swap l, by rw [inv]; exact h⟩⟩

/-- **The level of the cap `4`.** The numbers `p` and `q` are the distances of `1` and `2` from the line `35` on the screen, up to a common factor. -/
theorem cap_level (hS : Solid x) (F : Frame x d b e f g) (y0 : 0 < y) (z0 : 0 < z) (c1 : b 2 1 * y < d 2) (c2 : b 2 3 * y < d 2 * z) (c3 : d 3 * y < b 3 2 * z)
    (c4 : 1 < d 1 * (1 - y + z)) (c5 : z < d 3 * (1 - y + z)) {p q : ℝ} (hp : p = b 1 2 * (1 - y + z) - y) (hq : q = d 1 * (1 - y + z) - 1)
    (g1 : (1 - d 3 + b 3 2) * p ≤ b 3 2 * q + (b 1 2 - d 1 * y)) (g2 : (1 - d 3 + b 3 1) * q ≤ b 3 1 * p + (b 1 2 - d 1 * y))
    (h1 : ⟪ray x y (-z), x 6⟫ < ⟪ray x y (-z), x 4⟫) (h2 : ⟪ray x y (-z), x 4⟫ < ⟪ray x y (-z), x 2⟫) (h3 : ⟪ray x y (-z), x 4⟫ < ⟪ray x y (-z), x 5⟫) : IsLocallyRupert (univ.image x) := by
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have d3 := F.T.ck.d0
  have S0 : 0 < 1 - y + z := pos_of_mul_pos_right (by linarith) d1.le
  have c6 : 0 < b 1 2 - d 1 * y := by
    refine pos_of_mul_pos_right (a := b 2 1) ?_ F.T.cj.b0.le
    linarith [F.T.ij, mul_lt_mul_of_pos_left c1 d1]
  obtain ⟨⟨s123, s035, s025, s036, s016⟩, s024, s014, s235, s136, s124⟩ := face_signs hS F y (-z)
  have front : ∀ {t t' : Finset (Fin 7)} {s : ℝ}, Sign x (ray x y (-z)) t' s → t.image swap = t' → 0 < s → ∃ m, IsOuterNormal (x ∘ swap) t m ∧ 0 < ⟪m, ray x y (-z)⟫ := by
    rintro t _ s ⟨m, n, K, K0, k⟩ rfl h
    exact ⟨m, shows_swap n, by rw [k]; exact mul_pos K0 h⟩
  have back : ∀ {t t' : Finset (Fin 7)} {s : ℝ}, Sign x (ray x y (-z)) t' s → t.image swap = t' → s < 0 → ∃ m, IsOuterNormal (x ∘ swap) t m ∧ ⟪m, ray x y (-z)⟫ < 0 := by
    rintro t _ s ⟨m, n, K, K0, k⟩ rfl h
    exact ⟨m, shows_swap n, by rw [k]; exact mul_neg_of_pos_of_neg K0 h⟩
  have shows : ShowsFaces (x ∘ swap) (ray x y (-z)) {{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}} {{1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} := by
    constructor
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [front s016 (by decide) (by linarith), front s014 (by decide) (by linarith), front s036 (by decide) (by linarith), front s035 (by decide) c6,
        front s025 (by decide) (by linarith [F.T.ci.b1, mul_pos d1 z0]), front s024 (by decide) (by linarith [mul_pos F.T.ck.b0 z0])]
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      exacts [back s123 (by decide) (by linarith), back s136 (by decide) (by linarith [mul_pos d2 S0]), back s124 (by decide) (by linarith), back s235 (by decide) (by linarith)]
  by_contra hN
  have q0 : 0 < q := by rw [hq]; linarith
  have p0 : 0 < p := by
    rw [hp]
    refine pos_of_mul_pos_right (a := d 1) ?_ d1.le
    linarith [mul_pos F.T.ci.b0 (sub_pos.2 c4)]
  obtain ⟨m, m0, m1, m2, m3, m5⟩ := screen F (u := ray x y (-z)) (P := p + (d 1 * y - b 1 2)) (Q := q + (d 1 * y - b 1 2)) (R := d 1 * y - b 1 2) (by
    obtain ⟨ce, cf, cg⟩ := coords F y (-z)
    rw [ce, cf, cg, hp, hq]; ring)
  have m5' : ⟪m, x 5 - x 0⟫ = d 1 * y - b 1 2 := by
    refine mul_left_cancel₀ F.T.ci.D0.ne' ?_
    rw [m5, hp, hq]; simp only [D]; ring
  have m4 : D d b 3 1 2 * (⟪m, x 4 - x 0⟫ - (d 1 * y - b 1 2)) = b 3 1 * p + b 3 2 * q + (b 1 2 - d 1 * y) := by
    rw [mul_sub, F.T.ck.inner, m1, m2, m3]; simp only [D]; ring
  have D3 := F.T.ck.D0
  have k := (threeHeightsOfAHexagon (x ∘ swap) _ shows h1 h2 h3 (by rw [image_swap]; exact hN)).2 m m0 (by
    show ⟪m, x 5⟫ = ⟪m, x 3⟫
    rw [inner_sub_right] at m5' m3; linarith) (by
    show ⟪m, x 3⟫ < ⟪m, x 4⟫
    have : 0 < ⟪m, x 4 - x 0⟫ - (d 1 * y - b 1 2) := pos_of_mul_pos_right (by rw [m4]; linarith [mul_pos F.T.ck.b0 p0, mul_pos F.T.ck.b1 q0]) D3.le
    rw [inner_sub_right] at this m3; linarith)
  have k1 : p ≤ ⟪m, x 4 - x 0⟫ - (d 1 * y - b 1 2) := le_of_mul_le_mul_left (by rw [m4]; simp only [D]; linarith) D3
  have k2 : q ≤ ⟪m, x 4 - x 0⟫ - (d 1 * y - b 1 2) := le_of_mul_le_mul_left (by rw [m4]; simp only [D]; linarith) D3
  rw [inner_sub_right] at m1 m2 k1 k2
  rcases k with k | k
  · replace k : ⟪m, x 4⟫ < ⟪m, x 1⟫ := k
    linarith
  · replace k : ⟪m, x 4⟫ < ⟪m, x 2⟫ := k
    linarith

/-! ### The theorems -/

theorem prod_nonneg (a c : Fin 7) {u : ℝ³} (h : ⟪u, x a⟫ ≤ ⟪u, x c⟫) : 0 ≤ ⟪x c - x a, u⟫ := by rw [real_inner_comm, inner_sub_right]; linarith
theorem prod_pos (a c : Fin 7) {u : ℝ³} (h : ⟪u, x a⟫ < ⟪u, x c⟫) : 0 < ⟪x c - x a, u⟫ := by rw [real_inner_comm, inner_sub_right]; linarith

theorem _root_.MinimalityExtra.tricappedWithHubBetweenACornerAndACapIsLocallyRupert : TricappedWithHubBetweenACornerAndACapIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 y z u h
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T n1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap n2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot n3
  exact ⟨fun c1 c2 c3 c4 c5 c6 h1 h2 h3 => hub_weak hS F ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩ (prod_nonneg _ _ h1) (prod_nonneg _ _ h2) (prod_nonneg _ _ h3),
    fun c0 c1 c2 c3 c4 c5 c6 h1 h2 h3 => hub_closed hS F c0 c1 c2 c3 c4 c5 c6 (prod_pos _ _ h1) (prod_pos _ _ h2) (prod_pos _ _ h3)⟩

theorem _root_.MinimalityExtra.tricappedWithLevelOfACornerIsLocallyRupert : TricappedWithLevelOfACornerIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 y z c0 c1 u h
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T n1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap n2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot n3
  exact ⟨fun c2 c3 c4 c5 c6 h1 h2 h4 h0 h5 => level_weak hS F ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      (prod_nonneg _ _ h1) (prod_nonneg _ _ h2) (prod_nonneg _ _ h4) (prod_nonneg _ _ h0) (prod_nonneg _ _ h5),
    fun c2 c3 c4 c5 c6 h1 h2 h4 h0 h5 => level_closed hS F c0 c1 c2 c3 c4 c5 c6 (prod_pos _ _ h1) (prod_pos _ _ h2) (prod_pos _ _ h4) (prod_pos _ _ h0) (prod_pos _ _ h5)⟩

theorem _root_.MinimalityExtra.tricappedWithFourFallingHeightsIsLocallyRupert : TricappedWithFourFallingHeightsIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 y z c1 c2 u h
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T n1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap n2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot n3
  exact ⟨fun c3 c4 c5 h1 h2 h3 => fall_weak hS F ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩ (prod_nonneg _ _ h1) (prod_nonneg _ _ h2) (prod_nonneg _ _ h3),
    fun c3 c4 c5 h1 h2 h3 => fall_closed hS F c1 c2 c3 c4 c5 (prod_pos _ _ h1) (prod_pos _ _ h2) (prod_pos _ _ h3)⟩

theorem _root_.MinimalityExtra.tricappedWithLevelOfACapIsLocallyRupert : TricappedWithLevelOfACapIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 y z y0 z0 c1 c2 c3 c4 c5 p q g1 g2 u h h1 h2 h3
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T n1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap n2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot n3
  have hu : u = ray x y (-z) := by simp only [u, ray]; module
  simp only [h, hu] at h1 h2 h3
  exact cap_level hS F y0 z0 c1 c2 c3 c4 c5 rfl rfl g1 g2 h1 h2 h3

/-! ### Examples -/

/-- An example for `TricappedWithHubBetweenACornerAndACapIsLocallyRupert`. -/
noncomputable def ex1 : Fin 7 → ℝ³ :=
  ![0, !₂[7, 0, 9], !₂[6, 6, 8], !₂[0, 0, 11], !₂[57 / 7, 22 / 7, 124 / 21], !₂[-15 / 11, 48 / 11, 71 / 11], !₂[20 / 11, -36 / 11, 79 / 11]]

theorem ex1_solid : Solid ex1 := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], ex1 j⟫ = ⟪!₂[a, c, e], ex1 i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], ex1 j⟫ < ⟪!₂[a, c, e], ex1 i⟫)) →
      ∃ m, IsOuterNormal ex1 t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 54 (-61) (-42) ?_
  on_goal 2 => refine key _ 324 (-373) (-252) ?_
  on_goal 3 => refine key _ 36 104 (-105) ?_
  on_goal 4 => refine key _ (-1) 13 (-9) ?_
  on_goal 5 => refine key _ (-16) (-5) 0 ?_
  on_goal 6 => refine key _ (-9) (-5) 0 ?_
  on_goal 7 => refine key _ 4 3 14 ?_
  on_goal 8 => refine key _ 324 89 210 ?_
  on_goal 9 => refine key _ 36 (-127) 126 ?_
  on_goal 10 => refine key _ (-52) 115 126 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [ex1, inner3] <;> norm_num)

theorem ex1_view : (1 / 4 : ℝ) • (ex1 2 - ex1 0) - (ex1 1 - ex1 0) + (17 / 20 : ℝ) • (ex1 3 - ex1 0) = !₂[-11 / 2, 3 / 2, 47 / 20] := by
  ext l; fin_cases l <;> simp [ex1] <;> norm_num

theorem ex1_numbers : IsCapWithNumbers ex1 1 2 3 5 (9 / 4) 2 2 ∧ IsCapWithNumbers ex1 2 1 3 6 (3 / 2) 2 (5 / 4) ∧ IsCapWithNumbers ex1 3 1 2 4 (9 / 4) (15 / 4) (11 / 4) := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [ex1]

theorem ex1_isLocallyRupert : IsLocallyRupert (univ.image ex1) := by
  obtain ⟨n1, n2, n3⟩ := ex1_numbers
  refine (tricappedWithHubBetweenACornerAndACapIsLocallyRupert ex1 (9 / 4) 2 2 (3 / 2) 2 (5 / 4) (9 / 4) (15 / 4) (11 / 4) ex1_solid n1 n2 n3 (1 / 4) (17 / 20)).2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
  all_goals simp only [ex1_view, inner3]; norm_num [ex1]

/-- An example for `TricappedWithLevelOfACornerIsLocallyRupert`. -/
noncomputable def ex2 : Fin 7 → ℝ³ :=
  ![0, !₂[-5, 0, 4], !₂[-5, -3, 3], !₂[0, 0, 6], !₂[-185 / 34, -27 / 17, 44 / 17], !₂[5 / 7, -18 / 7, 2], !₂[-10 / 11, 21 / 11, 45 / 11]]

theorem ex2_solid : Solid ex2 := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], ex2 j⟫ = ⟪!₂[a, c, e], ex2 i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], ex2 j⟫ < ⟪!₂[a, c, e], ex2 i⟫)) →
      ∃ m, IsOuterNormal ex2 t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ (-36) 50 (-45) ?_
  on_goal 2 => refine key _ (-84) 185 (-105) ?_
  on_goal 3 => refine key _ (-102) (-115) (-285) ?_
  on_goal 4 => refine key _ (-12) (-85) (-105) ?_
  on_goal 5 => refine key _ 18 5 0 ?_
  on_goal 6 => refine key _ 21 10 0 ?_
  on_goal 7 => refine key _ (-6) (-5) 15 ?_
  on_goal 8 => refine key _ (-6) (-1) 3 ?_
  on_goal 9 => refine key _ (-42) 85 105 ?_
  on_goal 10 => refine key _ 6 (-31) 21 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [ex2, inner3] <;> norm_num)

theorem ex2_view : (5 / 4 : ℝ) • (ex2 2 - ex2 0) - (ex2 1 - ex2 0) + (9 / 20 : ℝ) • (ex2 3 - ex2 0) = !₂[-5 / 4, -15 / 4, 49 / 20] := by
  ext l; fin_cases l <;> simp [ex2] <;> norm_num

theorem ex2_numbers : IsCapWithNumbers ex2 1 2 3 5 (7 / 4) (3 / 2) 1 ∧ IsCapWithNumbers ex2 2 1 3 6 (7 / 4) (9 / 4) (5 / 4) ∧ IsCapWithNumbers ex2 3 1 2 4 (7 / 4) (19 / 4) (9 / 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [ex2]

theorem ex2_isLocallyRupert : IsLocallyRupert (univ.image ex2) := by
  obtain ⟨n1, n2, n3⟩ := ex2_numbers
  refine (tricappedWithLevelOfACornerIsLocallyRupert ex2 (7 / 4) (3 / 2) 1 (7 / 4) (9 / 4) (5 / 4) (7 / 4) (19 / 4) (9 / 2) ex2_solid n1 n2 n3 (5 / 4) (9 / 20) (by norm_num) (by norm_num)).2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [ex2_view, inner3]; norm_num [ex2]

/-- An example for `TricappedWithFourFallingHeightsIsLocallyRupert`. -/
noncomputable def ex3 : Fin 7 → ℝ³ :=
  ![0, !₂[4, 0, 7], !₂[5, -3, 6], !₂[0, 0, 8], !₂[91 / 20, -33 / 20, 97 / 20], !₂[-4 / 9, -8 / 3, 35 / 9], !₂[6 / 7, 12 / 7, 83 / 14]]

theorem ex3_solid : Solid ex3 := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], ex3 j⟫ = ⟪!₂[a, c, e], ex3 i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], ex3 j⟫ < ⟪!₂[a, c, e], ex3 i⟫)) →
      ∃ m, IsOuterNormal ex3 t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 77 83 (-44) ?_
  on_goal 2 => refine key _ 21 31 (-12) ?_
  on_goal 3 => refine key _ 93 (-61) (-108) ?_
  on_goal 4 => refine key _ 39 (-199) (-132) ?_
  on_goal 5 => refine key _ (-6) 1 0 ?_
  on_goal 6 => refine key _ (-2) 1 0 ?_
  on_goal 7 => refine key _ 1 (-1) 4 ?_
  on_goal 8 => refine key _ 3 1 0 ?_
  on_goal 9 => refine key _ 3 13 12 ?_
  on_goal 10 => refine key _ (-63) (-193) 132 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [ex3, inner3] <;> norm_num)

theorem ex3_view : (19 / 20 : ℝ) • (ex3 2 - ex3 0) - (ex3 1 - ex3 0) + (9 / 20 : ℝ) • (ex3 3 - ex3 0) = !₂[3 / 4, -57 / 20, 23 / 10] := by
  ext l; fin_cases l <;> simp [ex3] <;> norm_num

theorem ex3_numbers : IsCapWithNumbers ex3 1 2 3 5 (11 / 4) 2 2 ∧ IsCapWithNumbers ex3 2 1 3 6 2 (13 / 4) (5 / 4) ∧ IsCapWithNumbers ex3 3 1 2 4 1 (9 / 4) (11 / 4) := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [ex3]

theorem ex3_isLocallyRupert : IsLocallyRupert (univ.image ex3) := by
  obtain ⟨n1, n2, n3⟩ := ex3_numbers
  refine (tricappedWithFourFallingHeightsIsLocallyRupert ex3 (11 / 4) 2 2 2 (13 / 4) (5 / 4) 1 (9 / 4) (11 / 4) ex3_solid n1 n2 n3 (19 / 20) (9 / 20) (by norm_num) (by norm_num)).2 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
  all_goals simp only [ex3_view, inner3]; norm_num [ex3]

/-- An example for `TricappedWithLevelOfACapIsLocallyRupert`. -/
noncomputable def ex4 : Fin 7 → ℝ³ :=
  ![0, !₂[-4, 0, 2], !₂[-4, 3, 0], !₂[0, 0, 4], !₂[-32 / 7, 3 / 2, 1 / 7], !₂[2, 3, 1], !₂[-4 / 3, -3 / 2, 3]]

theorem ex4_solid : Solid ex4 := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], ex4 j⟫ = ⟪!₂[a, c, e], ex4 i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], ex4 j⟫ < ⟪!₂[a, c, e], ex4 i⟫)) →
      ∃ m, IsOuterNormal ex4 t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ (-7) (-20) (-14) ?_
  on_goal 2 => refine key _ (-9) (-28) (-18) ?_
  on_goal 3 => refine key _ (-3) (-4) (-54) ?_
  on_goal 4 => refine key _ 3 4 (-18) ?_
  on_goal 5 => refine key _ 3 (-2) 0 ?_
  on_goal 6 => refine key _ 9 (-8) 0 ?_
  on_goal 7 => refine key _ (-3) 4 6 ?_
  on_goal 8 => refine key _ (-9) 4 6 ?_
  on_goal 9 => refine key _ (-9) (-4) 18 ?_
  on_goal 10 => refine key _ (-3) 20 18 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [ex4, inner3] <;> norm_num)

theorem ex4_view : (1 / 2 : ℝ) • (ex4 2 - ex4 0) - (ex4 1 - ex4 0) - (2 / 5 : ℝ) • (ex4 3 - ex4 0) = !₂[2, 3 / 2, -18 / 5] := by
  ext l; fin_cases l <;> simp [ex4] <;> norm_num

theorem ex4_numbers : IsCapWithNumbers ex4 1 2 3 5 3 2 2 ∧ IsCapWithNumbers ex4 2 1 3 6 (3 / 2) (5 / 2) 1 ∧ IsCapWithNumbers ex4 3 1 2 4 2 (9 / 2) (7 / 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [ex4]

theorem ex4_isLocallyRupert : IsLocallyRupert (univ.image ex4) := by
  obtain ⟨n1, n2, n3⟩ := ex4_numbers
  refine tricappedWithLevelOfACapIsLocallyRupert ex4 3 2 2 (3 / 2) (5 / 2) 1 2 (9 / 2) (7 / 2) ex4_solid n1 n2 n3 (1 / 2) (2 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
  all_goals simp only [ex4_view, inner3]; norm_num [ex4]

end Minimality.FourViews
