module

public import MinimalityExtra.OutlineWithOneApex
public import MinimalityExtra.EdgeShadowRules
public import MinimalityExtra.ThreeBalancedVerticesAlgebra

/-!
# Bipyramids over a pentagon with three balanced vertices

Proofs of `BipyramidWithThreeBalancedVerticesIsLocallyRupert` and `BipyramidWithAnUnbalancedVertexIsLocallyRupert`. The inequalities are in `ThreeBalancedVerticesAlgebra`.

- `pt`, `Chart`, `chart`: The bipyramid in coordinates. The wide angle is at `A`, which is `x 4`. The vertices `B`, `C`, `D`, `E` are `x 0`, `x 1`, `x 2`, `x 3`. The numbers are those of `ThreeBalancedVerticesAlgebra`.
- `Chart.cenD`, `Chart.lab`, `Chart.closure`: The views of `ThreeBalancedVerticesAlgebra` as views of the solid. `Chart.cone`: The outline around `B`, in a view from a point of `AC` to a point of `PQ`.
- `case_w`, `case_ring`, `case_quad`: The three pairs of views. The second outline is `B C D E Q` or `B C D Q`, the pentagon, or `B P E Q`.
- `edge_b`: The theorem about an apex edge, for the edge from `B` to `Q`. `all_cases`: Everything together, for one of the two orders of the apexes.
- `Hyp`: The conditions with normalized normals. `Hyp.flip`: The exchange of the apexes. `Pre`: The conditions for all normals.
- `At`: The conditions at one vertex. `At.step`, `At.mirror`: The symmetries of the pentagon. `At.pair`: There are not outlines on both sides of the vertex.
- `balanced`: Which vertices are balanced. `three`: The first theorem. `two_wide`: Two wide angles. `wide_all`, `wide_of_not`: All rotations.
- `contains`: The second theorem contains the first one and `BipyramidWithOneBalancedVertexIsLocallyRupert`.
- `ex`: An example with integers.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ThreeBalancedVertices

open Minimality.TricappedViews (Side off off')
open EdgeViewOfABipyramid (near rename)
open CentersOfABipyramid (Cen cen_of ρ τ ρ_inj τ_inj)
open OneBalancedVertex TwoWideAngles OutlineOverASide OutlineWithOneApex
open PairOfOutlines (turn turn_smul turn_pos outline_map)

variable {A B P Q z w v : ℝ³} {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {p q r s t l i j k a b c d e a' b' c' d' e' δ α β γ : ℝ}

/-! ### Coordinates. The vertices `B`, `C`, `D`, `E`, `A` are `x 0`, `x 1`, `x 2`, `x 3`, `x 4`. -/

/-- The vector with the coordinates `α`, `β`, `γ`. The origin is the midpoint of `x 5` and `x 6`, and `x 4`, `x 0`, `x 5` are the unit vectors. -/
noncomputable def pt (x : Fin 7 → ℝ³) (α β γ : ℝ) : ℝ³ := α • (x 4 - x 6) + β • (x 0 - x 6) + ((γ - α - β) / 2) • (x 5 - x 6)

theorem pt_sub (α β γ α' β' γ' : ℝ) : pt x α β γ - pt x α' β' γ' = pt x (α - α') (β - β') (γ - γ') := by simp only [pt]; module
theorem pt_smul (m α β γ : ℝ) : m • pt x α β γ = pt x (m * α) (m * β) (m * γ) := by simp only [pt]; module

theorem h4 : x 4 - x 6 = pt x 1 0 1 := by simp only [pt]; module
theorem h0 : x 0 - x 6 = pt x 0 1 1 := by simp only [pt]; module
theorem h5 : x 5 - x 6 = pt x 0 0 2 := by simp only [pt]; module
theorem h6 : x 6 - x 6 = pt x 0 0 0 := by simp only [pt]; module

theorem diff {X Y : ℝ³} (hX : X - x 6 = pt x α β γ) {α' β' γ' : ℝ} (hY : Y - x 6 = pt x α' β' γ') : X - Y = pt x (α - α') (β - β') (γ - γ') := by
  rw [← sub_sub_sub_cancel_right X Y (x 6), hX, hY, pt_sub]

theorem det_pt (α β γ α' β' γ' u v w : ℝ) : det3 (pt x α β γ) (pt x α' β' γ') (pt x u v w) =
    br (x 5) (x 6) (x 4) (x 0 - x 6) / 2 * (α * (β' * w - γ' * v) - β * (α' * w - γ' * u) + γ * (α' * v - β' * u)) := by
  simp only [pt, br]
  generalize x 4 - x 6 = X
  generalize x 0 - x 6 = Y
  generalize x 5 - x 6 = Z
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The turn of a path at the corner `Y`. -/
theorem tri {X Y Z : ℝ³} {a1 b1 c1 a2 b2 c2 a3 b3 c3 : ℝ} (hX : X - x 6 = pt x a1 b1 c1) (hY : Y - x 6 = pt x a2 b2 c2) (hZ : Z - x 6 = pt x a3 b3 c3) (α β γ : ℝ) :
    det3 (Y - X) (Z - Y) (pt x α β γ) = br (x 5) (x 6) (x 4) (x 0 - x 6) / 2 *
      ((a2 - a1) * ((b3 - b2) * γ - (c3 - c2) * β) - (b2 - b1) * ((a3 - a2) * γ - (c3 - c2) * α) + (c2 - c1) * ((a3 - a2) * β - (b3 - b2) * α)) := by
  rw [diff hY hX, diff hZ hY, det_pt]

theorem br_pt (X : ℝ³) (α β γ : ℝ) : br (x 5) (x 6) X (pt x α β γ) = α * br (x 5) (x 6) X (x 4 - x 6) + β * br (x 5) (x 6) X (x 0 - x 6) := by
  have := br_axis (P := x 5) (Q := x 6) X
  have e1 : pt x α β γ = (1 : ℝ) • (α • (x 4 - x 6) + β • (x 0 - x 6)) + ((γ - α - β) / 2) • (x 5 - x 6) := by simp only [pt]; module
  rw [e1, br_comb, br_comb, this]; ring

theorem face_q {n : ℝ³} (hA : ⟪n, A - Q⟫ = 0) (hB : ⟪n, B - Q⟫ = 0) (hP : ⟪n, P - Q⟫ = -1) (X : ℝ³) :
    det3 (B - A) (Q - B) X = -(br P Q A (B - Q) * ⟪n, X⟫) ∧ det3 (A - Q) (B - A) X = -(br P Q A (B - Q) * ⟪n, X⟫) := by
  have k0 : ⟪n, B - A⟫ = 0 := by rw [sp _ _ _ Q, hA, hB, sub_self]
  have k1 := OutlineOverASide.parallel (n := n) (x := B - A) (y := Q - B) (g := P - Q) (w := X) k0 (by rw [← neg_sub, inner_neg_right, hB, neg_zero])
  have k2 := OutlineOverASide.parallel (n := n) (x := A - Q) (y := B - A) (g := P - Q) (w := X) hA k0
  have f1 : det3 (B - A) (Q - B) (P - Q) = br P Q A (B - Q) := by simp only [br, det3, PiLp.sub_apply]; ring
  have f2 : det3 (A - Q) (B - A) (P - Q) = br P Q A (B - Q) := by simp only [br, det3, PiLp.sub_apply]; ring
  rw [hP, f1] at k1
  rw [hP, f2] at k2
  exact ⟨by linarith, by linarith⟩

/-- The turn of the pentagon at `B`, with the numbers of `Joint`. -/
theorem turn_joint {C D E : ℝ³} {a b c d e a' b' c' d' e' : ℝ³} {m m' : ℝ} (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (m0 : 0 < m) (m0' : 0 < m') (h : ∀ z, ⟪b, z⟫ = ⟪a, z⟫ + m * br P Q B z)
    (h' : ∀ z, ⟪b', z⟫ = ⟪a', z⟫ + m' * br P Q B z) : ∃ κ : ℝ, 0 < κ ∧ ∀ w, det3 (B - A) (C - B) w = κ * (m' * ⟪b, w⟫ - m * ⟪b', w⟫) := by
  have p : 0 < m + m' := add_pos m0 m0'
  have e1 : m' / (m + m') * (m + m') = m' := div_mul_cancel₀ _ p.ne'
  have J : Arm B P Q a b a' b' (m' / (m + m')) (m + m') :=
    ⟨div_pos m0' p, (div_lt_one p).2 (by linarith), p, fun z => by rw [h, sub_mul, e1]; ring, fun z => by rw [h', e1]⟩
  obtain ⟨κ, κ0, f⟩ := turn_eq R.s1 R.s2 J R.o2
  refine ⟨κ / (m + m'), div_pos κ0 p, fun w => ?_⟩
  rw [f]
  have e2 : 1 - m' / (m + m') = m / (m + m') := by rw [eq_div_iff p.ne', sub_mul, e1]; ring
  rw [e2]; ring

/-- The bipyramid in coordinates. -/
structure Chart (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (p q r s t l i j k a b c d e a' b' c' d' e' : ℝ) : Prop where
  N : Nums p q r s t l i j k a b c d e a' b' c' d' e'
  δ0 : 0 < br (x 5) (x 6) (x 4) (x 0 - x 6)
  h1 : x 1 - x 6 = pt x (-p) q (i + 1)
  h2 : x 2 - x 6 = pt x (-r) (-s) (j + 1)
  h3 : x 3 - x 6 = pt x (-t) (-l) (k + 1)
  U4 : ∀ α β γ, ⟪U 4, pt x α β γ⟫ = (α + β + γ) / 2
  U0 : ∀ α β γ, ⟪U 0, pt x α β γ⟫ = (α + β + γ - b * α) / 2
  U1 : ∀ α β γ, ⟪U 1, pt x α β γ⟫ = (α + β + γ - b * α - c * (p * β + q * α)) / 2
  U2 : ∀ α β γ, ⟪U 2, pt x α β γ⟫ = (α + β + γ - a * β - e * (l * α - t * β)) / 2
  U3 : ∀ α β γ, ⟪U 3, pt x α β γ⟫ = (α + β + γ - a * β) / 2
  V4 : ∀ α β γ, ⟪V 4, pt x α β γ⟫ = (α + β - γ) / 2
  V0 : ∀ α β γ, ⟪V 0, pt x α β γ⟫ = (α + β - γ - b' * α) / 2
  V1 : ∀ α β γ, ⟪V 1, pt x α β γ⟫ = (α + β - γ - b' * α - c' * (p * β + q * α)) / 2
  V2 : ∀ α β γ, ⟪V 2, pt x α β γ⟫ = (α + β - γ - a' * β - e' * (l * α - t * β)) / 2
  V3 : ∀ α β γ, ⟪V 3, pt x α β γ⟫ = (α + β - γ - a' * β) / 2
  T0 : ∃ κ : ℝ, 0 < κ ∧ ∀ w, det3 (x 1 - x 0) (x 2 - x 1) w = κ * (c' * ⟪U 1, w⟫ - c * ⟪V 1, w⟫)
  T1 : ∃ κ : ℝ, 0 < κ ∧ ∀ w, det3 (x 2 - x 1) (x 3 - x 2) w = κ * (d' * ⟪U 2, w⟫ - d * ⟪V 2, w⟫)
  T2 : ∃ κ : ℝ, 0 < κ ∧ ∀ w, det3 (x 3 - x 2) (x 4 - x 3) w = κ * (e' * ⟪U 3, w⟫ - e * ⟪V 3, w⟫)
  T3 : ∃ κ : ℝ, 0 < κ ∧ ∀ w, det3 (x 4 - x 3) (x 0 - x 4) w = κ * (a' * ⟪U 4, w⟫ - a * ⟪V 4, w⟫)
  T4 : ∃ κ : ℝ, 0 < κ ∧ ∀ w, det3 (x 0 - x 4) (x 1 - x 0) w = κ * (b' * ⟪U 0, w⟫ - b * ⟪V 0, w⟫)

/-- Every vector has coordinates. -/
theorem co (δ0 : br (x 5) (x 6) (x 4) (x 0 - x 6) = δ) (h : 0 < δ) (y : ℝ³) (hα : br (x 5) (x 6) (x 0) y = -(α * δ)) (hβ : br (x 5) (x 6) (x 4) y = β * δ) : ∃ γ, y = pt x α β γ := by
  have id : br (x 5) (x 6) (x 4) (x 0 - x 6) • y = br (x 5) (x 6) (x 4) y • (x 0 - x 6) - br (x 5) (x 6) (x 0) y • (x 4 - x 6) + det3 (x 4 - x 6) (x 0 - x 6) y • (x 5 - x 6) := by
    ext i; fin_cases i <;> simp [br, det3] <;> ring
  rw [δ0, hα, hβ] at id
  generalize det3 (x 4 - x 6) (x 0 - x 6) y = m at id
  refine ⟨α + β + 2 * (δ⁻¹ * m), ?_⟩
  have k := congrArg (δ⁻¹ • ·) id
  simp only [smul_add, smul_sub, smul_smul, neg_smul, smul_neg] at k
  rw [inv_mul_cancel₀ h.ne', one_smul, show δ⁻¹ * (β * δ) = β by field_simp, show δ⁻¹ * (α * δ) = α by field_simp] at k
  rw [k]; simp only [pt]; module

theorem chart (G : Good x U V) (ht : 0 ≤ br (x 5) (x 6) (x 0) (x 3 - x 6)) (hq : 0 < br (x 5) (x 6) (x 4) (x 1 - x 6)) (hs : 0 < br (x 5) (x 6) (x 2) (x 4 - x 6)) :
    ∃ p q r s t l i j k a b c d e a' b' c' d' e', Chart x U V p q r s t l i j k a b c d e a' b' c' d' e' := by
  have R := G
  have hr : 0 < br (x 5) (x 6) (x 0) (x 2 - x 6) := by
    have := R.rot.rot.rot.mirror.wide (by rwa [br_flip'])
    rwa [br_flip'] at this
  have δ0 := R.o5
  obtain ⟨δ, hδ⟩ : ∃ δ, br (x 5) (x 6) (x 4) (x 0 - x 6) = δ := ⟨_, rfl⟩
  have dv : ∀ y : ℝ, ∃ z, y = z * δ := fun y => ⟨y / δ, by rw [div_mul_cancel₀]; rw [← hδ]; exact δ0.ne'⟩
  obtain ⟨p, hp⟩ := dv (br (x 5) (x 6) (x 0) (x 1 - x 6))
  obtain ⟨q, hq'⟩ := dv (br (x 5) (x 6) (x 4) (x 1 - x 6))
  obtain ⟨r, hr'⟩ := dv (br (x 5) (x 6) (x 0) (x 2 - x 6))
  obtain ⟨s, hs'⟩ := dv (br (x 5) (x 6) (x 2) (x 4 - x 6))
  obtain ⟨t, ht'⟩ := dv (br (x 5) (x 6) (x 0) (x 3 - x 6))
  obtain ⟨l, hl'⟩ := dv (br (x 5) (x 6) (x 3) (x 4 - x 6))
  have o1 := R.o1
  have o3 := R.o3
  have o4 := R.o4
  rw [hδ] at δ0
  rw [hp] at o1
  rw [hl'] at o4
  rw [hq'] at hq
  rw [hr'] at hr
  rw [hs'] at hs
  rw [ht'] at ht
  have ps : ∀ {y : ℝ}, 0 < y * δ → 0 < y := fun h => pos_of_mul_pos_left h δ0.le
  obtain ⟨i', h1⟩ := co hδ δ0 (x 1 - x 6) (α := -p) (β := q) (by rw [hp]; ring) hq'
  obtain ⟨j', h2⟩ := co hδ δ0 (x 2 - x 6) (α := -r) (β := -s) (by rw [hr']; ring) (by rw [br_anti, hs']; ring)
  obtain ⟨k', h3⟩ := co hδ δ0 (x 3 - x 6) (α := -t) (β := -l) (by rw [ht']; ring) (by rw [br_anti, hl']; ring)
  -- the determinants
  have b0 : ∀ α β γ, br (x 5) (x 6) (x 0) (pt x α β γ) = -(α * δ) := fun α β γ => by rw [br_pt, br_self, br_anti, hδ]; ring
  have b1 : ∀ α β γ, br (x 5) (x 6) (x 1) (pt x α β γ) = -((p * β + q * α) * δ) := fun α β γ => by rw [br_pt, br_anti (x 1), br_anti (x 1), hp, hq']; ring
  have b2 : ∀ α β γ, br (x 5) (x 6) (x 2) (pt x α β γ) = (s * α - r * β) * δ := fun α β γ => by rw [br_pt, br_anti (x 2) (x 0), hr', hs']; ring
  have b3 : ∀ α β γ, br (x 5) (x 6) (x 3) (pt x α β γ) = (l * α - t * β) * δ := fun α β γ => by rw [br_pt, br_anti (x 3) (x 0), ht', hl']; ring
  have b4 : ∀ α β γ, br (x 5) (x 6) (x 4) (pt x α β γ) = β * δ := fun α β γ => by rw [br_pt, br_self, hδ]; ring
  obtain ⟨b, B0, jb⟩ := R.j1
  obtain ⟨c, C0, jc⟩ := R.j2
  obtain ⟨d, D0, jd⟩ := R.j3
  obtain ⟨e, E0, je⟩ := R.j4
  obtain ⟨a, A0, ja⟩ := R.j5
  obtain ⟨b', B0', jb'⟩ := R.k1
  obtain ⟨c', C0', jc'⟩ := R.k2
  obtain ⟨d', D0', jd'⟩ := R.k3
  obtain ⟨e', E0', je'⟩ := R.k4
  obtain ⟨a', A0', ja'⟩ := R.k5
  have two : ∀ {y : ℝ}, 0 < y → 0 < 2 * y * δ := fun h => mul_pos (mul_pos two_pos h) δ0
  have pi : ∀ (n : ℝ³) (α β γ : ℝ), ⟪n, pt x α β γ⟫ = α * ⟪n, x 4 - x 6⟫ + β * ⟪n, x 0 - x 6⟫ + (γ - α - β) / 2 * ⟪n, x 5 - x 6⟫ := fun n α β γ => by
    simp only [pt, inner_add_right, real_inner_smul_right]
  have u4 : ∀ α β γ, ⟪U 4, pt x α β γ⟫ = (α + β + γ) / 2 := fun α β γ => by rw [pi, R.s5.uA, R.s5.uB, R.s5.ug]; ring
  have v4 : ∀ α β γ, ⟪V 4, pt x α β γ⟫ = (α + β - γ) / 2 := fun α β γ => by rw [pi, R.s5.vA, R.s5.vB, R.s5.vg]; ring
  have u0 : ∀ α β γ, ⟪U 0, pt x α β γ⟫ = (α + β + γ - (2 * b * δ) * α) / 2 := fun α β γ => by rw [jb, u4, b0]; ring
  have v0 : ∀ α β γ, ⟪V 0, pt x α β γ⟫ = (α + β - γ - (2 * b' * δ) * α) / 2 := fun α β γ => by rw [jb', v4, b0]; ring
  have u1 : ∀ α β γ, ⟪U 1, pt x α β γ⟫ = (α + β + γ - (2 * b * δ) * α - (2 * c * δ) * (p * β + q * α)) / 2 := fun α β γ => by rw [jc, u0, b1]; ring
  have v1 : ∀ α β γ, ⟪V 1, pt x α β γ⟫ = (α + β - γ - (2 * b' * δ) * α - (2 * c' * δ) * (p * β + q * α)) / 2 := fun α β γ => by rw [jc', v0, b1]; ring
  have u3 : ∀ α β γ, ⟪U 3, pt x α β γ⟫ = (α + β + γ - (2 * a * δ) * β) / 2 := fun α β γ => by have := ja (pt x α β γ); rw [u4, b4] at this; linarith
  have v3 : ∀ α β γ, ⟪V 3, pt x α β γ⟫ = (α + β - γ - (2 * a' * δ) * β) / 2 := fun α β γ => by have := ja' (pt x α β γ); rw [v4, b4] at this; linarith
  have u2 : ∀ α β γ, ⟪U 2, pt x α β γ⟫ = (α + β + γ - (2 * a * δ) * β - (2 * e * δ) * (l * α - t * β)) / 2 := fun α β γ => by have := je (pt x α β γ); rw [u3, b3] at this; linarith
  have v2 : ∀ α β γ, ⟪V 2, pt x α β γ⟫ = (α + β - γ - (2 * a' * δ) * β - (2 * e' * δ) * (l * α - t * β)) / 2 := fun α β γ => by have := je' (pt x α β γ); rw [v3, b3] at this; linarith
  have w2 : ∀ α β γ, ⟪U 2, pt x α β γ⟫ = ⟪U 1, pt x α β γ⟫ + d * ((s * α - r * β) * δ) := fun α β γ => by rw [jd, b2]
  have w2' : ∀ α β γ, ⟪V 2, pt x α β γ⟫ = ⟪V 1, pt x α β γ⟫ + d' * ((s * α - r * β) * δ) := fun α β γ => by rw [jd', b2]
  have cα := w2 1 0 0
  have cβ := w2 0 1 0
  have cα' := w2' 1 0 0
  have cβ' := w2' 0 1 0
  rw [u2, u1] at cα cβ
  rw [v2, v1] at cα' cβ'
  have TT : ∀ {A B C D E a b c d e a' b' c' d' e' : ℝ³} {m m' : ℝ}, Ring A B C D E (x 5) (x 6) a b c d e a' b' c' d' e' → 0 < m → 0 < m' → (∀ z, ⟪b, z⟫ = ⟪a, z⟫ + m * br (x 5) (x 6) B z) →
      (∀ z, ⟪b', z⟫ = ⟪a', z⟫ + m' * br (x 5) (x 6) B z) → ∃ κ : ℝ, 0 < κ ∧ ∀ w, det3 (B - A) (C - B) w = κ * ((2 * m' * δ) * ⟪b, w⟫ - (2 * m * δ) * ⟪b', w⟫) := fun R m0 m0' h h' => by
    obtain ⟨κ, κ0, f⟩ := turn_joint R m0 m0' h h'
    refine ⟨κ / (2 * δ), div_pos κ0 (by linarith), fun w => ?_⟩
    rw [f]; field_simp
  refine ⟨p, q, r, s, t, l, i' - 1, j' - 1, k' - 1, 2 * a * δ, 2 * b * δ, 2 * c * δ, 2 * d * δ, 2 * e * δ, 2 * a' * δ, 2 * b' * δ, 2 * c' * δ, 2 * d' * δ, 2 * e' * δ,
    ⟨ps o1, ps hq, ps hr, ps hs, ps o4, nonneg_of_mul_nonneg_left ht δ0, ?_, two A0, two B0, two C0, two D0, two E0, two A0', two B0', two C0', two D0', two E0', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by rw [hδ]; exact δ0, by rw [sub_add_cancel]; exact h1, by rw [sub_add_cancel]; exact h2, by rw [sub_add_cancel]; exact h3, u4, u0, u1, u2, u3, v4, v0, v1, v2, v3,
    TT R C0 C0' jc jc', TT R.rot D0 D0' jd jd', TT R.rot.rot E0 E0' je je', TT R.rot.rot.rot A0 A0' ja ja', TT R.rot.rot.rot.rot B0 B0' jb jb'⟩
  · rw [h3, b2] at o3; have := ps o3; linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · have := R.s1.uC; have := R.s2.uA; rw [h1, u1] at this; linarith
  · have := R.s2.vA; rw [h1, v1] at this; linarith
  · have := R.s2.uB; rw [h2, u1] at this; linarith
  · have := R.s2.vB; rw [h2, v1] at this; linarith
  · have := R.s3.uA; rw [h2, u2] at this; linarith
  · have := R.s3.vA; rw [h2, v2] at this; linarith
  · have := R.s4.uA; rw [h3, u3] at this; linarith
  · have := R.s4.vA; rw [h3, v3] at this; linarith
  · have h := R.s1.vD
    have h' := R.s4.vA
    rw [h3, v0] at h
    rw [h3, v3] at h'
    linarith

/-! ### Views in coordinates -/

section
variable (C : Chart x U V p q r s t l i j k a b c d e a' b' c' d' e')
include C

theorem Chart.cenD (h : CenD p q t l a b c e a' b' c' e') : ∃ z, Cell (U 1) (U 2) (U 3) (U 4) (U 0) (V 1) (V 2) (V 3) (V 4) (V 0) z := by
  obtain ⟨α, β, γ, ⟨g1, g2, g3, g4, g5⟩, k1, k2, k3, k4, k5⟩ := h
  exact ⟨pt x α β γ, by rw [C.U1]; linarith, by rw [C.U2]; linarith, by rw [C.U3]; linarith, by rw [C.U4]; linarith, by rw [C.U0]; linarith,
    by rw [C.V1]; linarith, by rw [C.V2]; linarith, by rw [C.V3]; linarith, by rw [C.V4]; linarith, by rw [C.V0]; linarith⟩

theorem Chart.lab (h : Lab p q r s i j a b' a') : CentersOfABipyramid.Lab (V 3) (U 3) (U 4) (V 0) (x 5 - x 1) (x 2 - x 1) := by
  obtain ⟨ρ, ρ0, g1, g2, g3, g4⟩ := h
  have e1 : ρ • (x 5 - x 1) - (x 2 - x 1) = pt x (ρ * p + r - p) (s + q - ρ * q) (ρ * (1 - i) - j + i) := by
    rw [diff h5 C.h1, diff C.h2 C.h1, pt_smul, pt_sub]; congr 1 <;> ring
  exact ⟨ρ, ρ0, by rw [e1, C.V3]; linarith, by rw [e1, C.U3]; linarith, by rw [e1, C.U4]; linarith, by rw [e1, C.V0]; linarith⟩

theorem Chart.closure (K : Cell (U 4) (U 0) (U 1) (U 2) (U 3) (V 4) (V 0) (V 1) (V 2) (V 3) z) (W : View p q t l a b c e a' b' c' e' α β γ) :
    pt x α β γ ≠ 0 ∧ pt x α β γ ∈ closure {w | Cell (U 4) (U 0) (U 1) (U 2) (U 3) (V 4) (V 0) (V 1) (V 2) (V 3) w} := by
  refine ⟨fun h => ?_, limit K ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have := C.U0 α β γ
    rw [h, inner_zero_right] at this
    linarith [W.u1]
  · rw [C.U4]; linarith [W.u0]
  · rw [C.U0]; linarith [W.u1]
  · rw [C.U1]; linarith [W.u2]
  · rw [C.U2]; linarith [W.u3]
  · rw [C.U3]; linarith [W.u4]
  · rw [C.V4]; linarith [W.v0]
  · rw [C.V0]; linarith [W.v1]
  · rw [C.V1]; linarith [W.v2]
  · rw [C.V2]; linarith [W.v3]
  · rw [C.V3]; linarith [W.v4]

/-- The turns of the quadrilateral around `B`, in a view from a point of `AC` to a point of `PQ`. -/
theorem Chart.cone {τ h : ℝ} (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1) (h1 : -1 ≤ h) (h2 : h ≤ 1) (i' : Fin 4) :
    0 ≤ turn (k := 1) x ![4, 5, 1, 6] i' (pt x (-(1 - τ) + τ * p) (-(τ * q)) (h - τ * i)) := by
  have δ0 := half_pos C.δ0
  have q0 := C.N.q0.le
  revert i'
  refine all4 ?_ ?_ ?_ ?_
  · change 0 ≤ det3 (x 5 - x 4) (x 1 - x 5) _
    rw [tri h4 h5 C.h1]
    exact mul_nonneg δ0.le (by linarith [mul_nonneg q0 (sub_nonneg.2 h2)])
  · change 0 ≤ det3 (x 1 - x 5) (x 6 - x 1) _
    rw [tri h5 C.h1 h6]
    exact mul_nonneg δ0.le (by linarith [mul_nonneg q0 (sub_nonneg.2 τ1)])
  · change 0 ≤ det3 (x 6 - x 1) (x 4 - x 6) _
    rw [tri C.h1 h6 h4]
    exact mul_nonneg δ0.le (by linarith [mul_nonneg q0 (show 0 ≤ 1 + h by linarith)])
  · change 0 ≤ det3 (x 4 - x 6) (x 5 - x 4) _
    rw [tri h6 h4 h5]
    exact mul_nonneg δ0.le (by linarith [mul_nonneg q0 τ0])

end

/-- As `finish`, for an outline that turns to the left. -/
theorem finish_left {n : ℕ} {r : Fin (n + 3) → Fin 7} (hr : Function.Injective r) (F : Faces x U V) (G : Good x U V) (O : HasOutline x v r) (i : Fin (n + 3)) (pos : 0 < turn x r i v)
    (tw : ∀ i, turn x r i w ≤ 0) (w0 : w ≠ 0) (hw : w ∈ closure {w | Cell (U 4) (U 0) (U 1) (U 2) (U 3) (V 4) (V 0) (V 1) (V 2) (V 3) w})
    (c : ∀ i, 0 ≤ turn (k := 1) x ![4, 5, 1, 6] i v) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  have inj : Function.Injective (![4, 5, 1, 6] : Fin 4 → Fin 7) := by decide
  have R := G
  refine twoOutlinesWithOppositeTurnsAreLocallyRupert 7 n 1 x r ![4, 5, 1, 6] v (-w) hr inj O (fun j => ?_) (neg_ne_zero.2 w0) ?_ L
  · change 0 ≤ turn x r j v * turn x r j (-w)
    rw [turn_neg]
    exact mul_nonneg ((signs hr O i).1 pos j).le (neg_nonneg.2 (tw j))
  · refine map_mem_closure continuous_neg hw fun w' K => ?_
    have K : Cell (U 4) (U 0) (U 1) (U 2) (U 3) (V 4) (V 0) (V 1) (V 2) (V 3) w' := K
    refine ⟨outline_of (F.cen0 K).neg, fun j => ?_⟩
    change turn (k := 1) x ![4, 5, 1, 6] j v * turn (k := 1) x ![4, 5, 1, 6] j (-w') ≤ 0
    have h4 : br (x 5) (x 6) (x 4) w' < 0 := by
      obtain ⟨m, m0, h⟩ := R.j5
      by_contra! k
      linarith [h w', mul_nonneg m0.le k, K.a, K.e]
    rw [turn_neg]
    exact mul_nonpos_of_nonneg_of_nonpos (c j) (neg_nonpos.2 (quad_pos inj (outline_of (F.cen0 K)) h4 j).le)

section
variable (F : Faces x U V) (G : Good x U V) (C : Chart x U V p q r s t l i j k a b c d e a' b' c' d' e')
  (Z : Cell (U 4) (U 0) (U 1) (U 2) (U 3) (V 4) (V 0) (V 1) (V 2) (V 3) z)
include F G C Z

/-- The second case: the view `w`, and the outline `B C D E Q` or `B C D Q`. -/
theorem case_w (K : Known p q r s b c b' c') (hC : (p * s + q * r) * d' ≤ 2) (h1 : b' * (2 - p * c) ≤ a' * (b' + (b + q * c) - 2)) (h2 : (b + q * c) * (2 - p * c) ≤ (a - p * c) * (b' + (b + q * c) - 2))
    (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  have N := C.N
  have R := G
  have δ0 := half_pos C.δ0
  have pb := sub_pos.2 (K.pb N)
  have qa := mul_pos N.q0 N.a0'
  have qc := mul_pos N.q0 N.c0
  have b0 := N.b0
  have dd := mul_pos N.D0 N.d0
  have le := mul_pos N.l0 N.e0
  obtain ⟨α, β, γ, W, α0, v1, u2⟩ := view_w N K h1 h2
  obtain ⟨w0, cl⟩ := C.closure Z W
  -- the turns in the view `w`
  have tC : det3 (x 1 - x 0) (x 2 - x 1) (pt x α β γ) ≤ 0 := by
    obtain ⟨κ, κ0, f⟩ := C.T0
    rw [f, C.U1, C.V1, u2]
    exact mul_nonpos_of_nonneg_of_nonpos κ0.le (by linarith [mul_nonneg N.c0.le W.v2])
  have tD : det3 (x 2 - x 1) (x 3 - x 2) (pt x α β γ) ≤ 0 := by
    obtain ⟨κ, κ0, f⟩ := C.T1
    have e1 : d' * ⟪U 2, pt x α β γ⟫ - d * ⟪V 2, pt x α β γ⟫ = d' * ⟪U 1, pt x α β γ⟫ - d * ⟪V 1, pt x α β γ⟫ := by
      rw [C.U2, C.V2, C.U1, C.V1]; linear_combination d' / 2 * u_three' N α β γ - d / 2 * v_three' N α β γ
    rw [f, e1, C.U1, C.V1, u2]
    exact mul_nonpos_of_nonneg_of_nonpos κ0.le (by linarith [mul_nonneg N.d0.le W.v2])
  have tB : det3 (x 0 - x 6) (x 1 - x 0) (pt x α β γ) ≤ 0 := by
    rw [(face_q R.s1.vA R.s1.vB R.s1.vg _).2, C.V0, v1]; simp
  have fE : ∀ X, det3 (x 3 - x 2) (x 6 - x 3) X = -(br (x 5) (x 6) (x 2) (x 3 - x 6) * ⟪V 2, X⟫) := fun X => (face_q R.s3.vA R.s3.vB R.s3.vg _).1
  have fD : ∀ X, det3 (x 2 - x 1) (x 6 - x 2) X = -(br (x 5) (x 6) (x 1) (x 2 - x 6) * ⟪V 1, X⟫) := fun X => (face_q R.s2.vA R.s2.vB R.s2.vg _).1
  -- the view from a point of `AC` near `C`
  by_cases h : (p * s + q * r) * d' < 2 ∨ l * e' < 2
  · obtain ⟨ε, ε0, ε1, εV⟩ : ∃ ε : ℝ, 0 < ε ∧ (ε < 1 ∧ ε * b' < 2 ∧ ε * (b' + q * c') < 2 ∧ ε * (p * b' + q * a') < p * b' - 2) ∧ ε * (l * e') + (1 - ε) * ((p * s + q * r) * d') < 2 := by
      have pq : 0 < p * b' + q * a' := by linarith
      rcases h with h | h
      · obtain ⟨ε, ε0, g1, g2, g3, g4⟩ := FiveWrongOrders.small (lt_min one_pos (sub_pos.2 h)) two_pos two_pos pb (1 + |l * e' - (p * s + q * r) * d'|) b' (b' + q * c') (p * b' + q * a')
        obtain ⟨g1, g5⟩ := lt_min_iff.1 g1
        have m1 := mul_nonneg ε0.le (abs_nonneg (l * e' - (p * s + q * r) * d'))
        have m2 := mul_le_mul_of_nonneg_left (le_abs_self (l * e' - (p * s + q * r) * d')) ε0.le
        exact ⟨ε, ε0, ⟨by linarith, g2, g3, g4⟩, by linarith⟩
      · obtain ⟨ε, ε0, g1, g2, g3, g4⟩ := FiveWrongOrders.small one_pos two_pos two_pos pb 1 b' (b' + q * c') (p * b' + q * a')
        exact ⟨ε, ε0, ⟨by linarith, g2, g3, g4⟩, by linarith [mul_pos ε0 (sub_pos.2 h), mul_nonneg (show 0 ≤ 1 - ε by linarith) (sub_nonneg.2 hC)]⟩
    obtain ⟨g1, g2, g3, g4⟩ := ε1
    obtain ⟨⟨-, z1, z2, z3, -⟩, y0, y1, y2, y3, y4⟩ := values N (1 - ε) 1
    have εb := mul_pos ε0 b0
    have εq := mul_pos ε0 qc
    have εa := mul_pos ε0 qa
    have co := C.cone (τ := 1 - ε) (h := 1) (by linarith) (by linarith) (by norm_num) le_rfl
    obtain ⟨v, hv⟩ : ∃ v, v = pt x (-(1 - (1 - ε)) + (1 - ε) * p) (-((1 - ε) * q)) (1 - (1 - ε) * i) := ⟨_, rfl⟩
    rw [← hv] at co
    have U0 : 0 < ⟪U 0, v⟫ := by rw [hv, C.U0, z1]; linarith
    have U1 : 0 < ⟪U 1, v⟫ := by rw [hv, C.U1, z2]; linarith
    have U2 : 0 < ⟪U 2, v⟫ := by rw [hv, C.U2, z3]; linarith [mul_pos ε0 le, mul_pos (show 0 < 1 - ε by linarith) dd]
    have V4 : 0 < ⟪V 4, v⟫ := by rw [hv, C.V4, y0]; linarith
    have V0 : ⟪V 0, v⟫ < 0 := by rw [hv, C.V0, y1]; linarith
    have V1 : ⟪V 1, v⟫ < 0 := by rw [hv, C.V1, y2]; linarith
    have V2 : ⟪V 2, v⟫ < 0 := by rw [hv, C.V2, y3]; linarith
    have V3 : 0 < ⟪V 3, v⟫ := by rw [hv, C.V3, y4]; linarith
    have O : HasOutline x v ![0, 1, 2, 3, 6] := ⟨by rintro rfl; simp at U0, all5 (sd F.a0 F.b0 (mul_neg_of_pos_of_neg U0 V0)) (sd F.a1 F.b1 (mul_neg_of_pos_of_neg U1 V1))
      (sd F.a2 F.b2 (mul_neg_of_pos_of_neg U2 V2)) (sd F.b2 F.b3 (mul_neg_of_neg_of_pos V2 V3)) (sd F.b4 F.b0 (mul_neg_of_pos_of_neg V4 V0))⟩
    refine finish_left (n := 2) (by decide) F G O 2 ?_ (all5 tC tD ?_ ?_ tB) w0 cl co L
    · change 0 < det3 (x 3 - x 2) (x 6 - x 3) v
      rw [fE]; exact neg_pos.2 (mul_neg_of_pos_of_neg R.o3 V2)
    · change det3 (x 3 - x 2) (x 6 - x 3) _ ≤ 0
      rw [fE, C.V2]; exact neg_nonpos.2 (mul_nonneg R.o3.le (by linarith [W.v3]))
    · change det3 (x 6 - x 3) (x 0 - x 6) _ ≤ 0
      rw [tri C.h3 h6 h0]
      refine mul_nonpos_of_nonneg_of_nonpos δ0.le ?_
      have := mul_nonneg (neg_nonneg.2 α0) (sub_pos.2 N.F).le
      have e1 := congrArg (α * ·) N.E2
      have e2 := congrArg (t * ·) v1
      linarith
  · push Not at h
    obtain ⟨h, h'⟩ := h
    have h : (p * s + q * r) * d' = 2 := le_antisymm hC h
    obtain ⟨ε, ε0, g1, g2, g3, g4⟩ := FiveWrongOrders.small one_pos two_pos two_pos pb 1 (b' + b / 2) (b' + q * c' + b / 2) (p * b')
    obtain ⟨⟨-, z1, z2, -, -⟩, y0, y1, y2, y3, -⟩ := values N (1 - ε) (1 - ε * b / 2)
    have εb := mul_pos ε0 b0
    have εb' := mul_pos ε0 N.b0'
    have εq := mul_pos ε0 qc
    have co := C.cone (τ := 1 - ε) (h := 1 - ε * b / 2) (by linarith) (by linarith) (by linarith) (by linarith)
    obtain ⟨v, hv⟩ : ∃ v, v = pt x (-(1 - (1 - ε)) + (1 - ε) * p) (-((1 - ε) * q)) (1 - ε * b / 2 - (1 - ε) * i) := ⟨_, rfl⟩
    rw [← hv] at co
    have U0 : 0 < ⟪U 0, v⟫ := by rw [hv, C.U0, z1]; linarith
    have U1 : 0 < ⟪U 1, v⟫ := by rw [hv, C.U1, z2]; linarith
    have V4 : 0 < ⟪V 4, v⟫ := by rw [hv, C.V4, y0]; linarith
    have V0 : ⟪V 0, v⟫ < 0 := by rw [hv, C.V0, y1]; linarith
    have V1 : ⟪V 1, v⟫ < 0 := by rw [hv, C.V1, y2]; linarith
    have V2 : 0 < ⟪V 2, v⟫ := by rw [hv, C.V2, y3, h]; linarith [mul_nonneg ε0.le (sub_nonneg.2 h')]
    have O : HasOutline x v ![0, 1, 2, 6] := ⟨by rintro rfl; simp at U0, all4 (sd F.a0 F.b0 (mul_neg_of_pos_of_neg U0 V0)) (sd F.a1 F.b1 (mul_neg_of_pos_of_neg U1 V1))
      (sd F.b1 F.b2 (mul_neg_of_neg_of_pos V1 V2)) (sd F.b4 F.b0 (mul_neg_of_pos_of_neg V4 V0))⟩
    refine finish_left (n := 1) (by decide) F G O 1 ?_ (all4 tC ?_ ?_ tB) w0 cl co L
    · change 0 < det3 (x 2 - x 1) (x 6 - x 2) v
      rw [fD]; exact neg_pos.2 (mul_neg_of_pos_of_neg R.o2 V1)
    · change det3 (x 2 - x 1) (x 6 - x 2) _ ≤ 0
      rw [fD, C.V1]; exact neg_nonpos.2 (mul_nonneg R.o2.le (by linarith [W.v2]))
    · change det3 (x 6 - x 2) (x 0 - x 6) _ ≤ 0
      rw [tri C.h2 h6 h0]
      refine mul_nonpos_of_nonneg_of_nonpos δ0.le ?_
      have := mul_nonneg (neg_nonneg.2 α0) (mul_pos N.D0 N.c0').le
      have e1 := congrArg (α * ·) N.D2
      have e2 := congrArg (r * ·) v1
      linarith

/-- The third case: the pentagon is the second outline. -/
theorem case_ring (K : Known p q r s b c b' c') (hC : (p * s + q * r) * d' ≤ 2) (hA : l * e' ≤ 2) (h1 : b' * (2 - p * c) ≤ a' * (b' + (b + q * c) - 2)) (h2 : (a - p * c) * (b' + (b + q * c) - 2) < (b + q * c) * (2 - p * c))
    (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  have N := C.N
  have R := G
  obtain ⟨α, β, γ, W, u2, v2, u4, v4, tB⟩ := view_ring N K h1 h2
  obtain ⟨-, cl⟩ := C.closure Z W
  obtain ⟨τ, τ0, τ1, k0, k1, k2, k3, k4⟩ := point_ring N hC hA
  obtain ⟨κ0, κp0, f0⟩ := C.T0
  obtain ⟨κ1, κp1, f1⟩ := C.T1
  obtain ⟨κ2, κp2, f2⟩ := C.T2
  obtain ⟨κ3, κp3, f3⟩ := C.T3
  obtain ⟨κ4, κp4, f4⟩ := C.T4
  -- the turns near the first view
  have T : ∀ i, turn (k := 2) x ![0, 1, 2, 3, 4] i (pt x α β γ) < 0 := by
    refine all5 ?_ ?_ ?_ ?_ ?_
    · change det3 (x 1 - x 0) (x 2 - x 1) _ < 0
      rw [f0, C.U1, C.V1, u2]
      exact mul_neg_of_pos_of_neg κp0 (by linarith [mul_pos N.c0 v2])
    · change det3 (x 2 - x 1) (x 3 - x 2) _ < 0
      have e1 : d' * ⟪U 2, pt x α β γ⟫ - d * ⟪V 2, pt x α β γ⟫ = d' * ⟪U 1, pt x α β γ⟫ - d * ⟪V 1, pt x α β γ⟫ := by
        rw [C.U2, C.V2, C.U1, C.V1]; linear_combination d' / 2 * u_three' N α β γ - d / 2 * v_three' N α β γ
      rw [f1, e1, C.U1, C.V1, u2]
      exact mul_neg_of_pos_of_neg κp1 (by linarith [mul_pos N.d0 v2])
    · change det3 (x 3 - x 2) (x 4 - x 3) _ < 0
      rw [f2, C.U3, C.V3, u4]
      exact mul_neg_of_pos_of_neg κp2 (by linarith [mul_pos N.e0 v4])
    · change det3 (x 4 - x 3) (x 0 - x 4) _ < 0
      have e1 : a' * ⟪U 4, pt x α β γ⟫ - a * ⟪V 4, pt x α β γ⟫ = a' * ⟪U 3, pt x α β γ⟫ - a * ⟪V 3, pt x α β γ⟫ := by rw [C.U4, C.V4, C.U3, C.V3]; ring
      rw [f3, e1, C.U3, C.V3, u4]
      exact mul_neg_of_pos_of_neg κp3 (by linarith [mul_pos N.a0 v4])
    · change det3 (x 0 - x 4) (x 1 - x 0) _ < 0
      rw [f4, C.U0, C.V0]
      exact mul_neg_of_pos_of_neg κp4 (by linarith)
  obtain ⟨v, Kv, Tv⟩ : ∃ v, Cell (U 4) (U 0) (U 1) (U 2) (U 3) (V 4) (V 0) (V 1) (V 2) (V 3) v ∧ ∀ i, turn (k := 2) x ![0, 1, 2, 3, 4] i v < 0 := by
    have op : ∀ᶠ v in 𝓝 (pt x α β γ), ∀ i, turn (k := 2) x ![0, 1, 2, 3, 4] i v < 0 := eventually_all.2 fun i => by
      have c : Continuous fun v => turn (k := 2) x ![0, 1, 2, 3, 4] i v := by simp only [turn, det3]; fun_prop
      exact c.continuousAt.eventually (gt_mem_nhds (T i))
    obtain ⟨v, h, h'⟩ := mem_closure_iff_nhds.1 cl _ op
    exact ⟨v, h', h⟩
  -- the second view
  have co := C.cone (τ := τ) (h := 1) τ0 τ1 (by norm_num) le_rfl
  obtain ⟨⟨z0, z1, z2, z3, z4⟩, y0, y1, y2, y3, y4⟩ := values N τ 1
  obtain ⟨w, hw⟩ : ∃ w, w = pt x (-(1 - τ) + τ * p) (-(τ * q)) (1 - τ * i) := ⟨_, rfl⟩
  rw [← hw] at co
  have τ1' := sub_nonneg.2 τ1
  have m1 := mul_nonneg τ1' N.b0.le
  have m2 := mul_nonneg τ1' (mul_pos N.q0 N.c0).le
  have m3 := mul_nonneg τ1' (mul_pos N.l0 N.e0).le
  have m4 := mul_nonneg τ0 (mul_pos N.D0 N.d0).le
  have m5 := mul_nonneg τ0 (mul_pos N.p0 N.b0).le
  have m6 := mul_nonneg τ0 (mul_pos N.q0 N.a0).le
  have h4 : br (x 5) (x 6) (x 4) v < 0 := by
    obtain ⟨m, m0, h⟩ := R.j5
    by_contra! k
    linarith [h v, mul_nonneg m0.le k, Kv.a, Kv.e]
  have inj : Function.Injective (![4, 5, 1, 6] : Fin 4 → Fin 7) := by decide
  have O := outline_of (F.cen0 Kv)
  have w0 : w ≠ 0 := fun h => by
    have e1 := C.U4 (-(1 - τ) + τ * p) (-(τ * q)) (1 - τ * i)
    have e2 := C.V4 (-(1 - τ) + τ * p) (-(τ * q)) (1 - τ * i)
    have e3 := C.U0 (-(1 - τ) + τ * p) (-(τ * q)) (1 - τ * i)
    rw [← hw, h, inner_zero_right] at e1 e2 e3
    rw [z0] at e1
    rw [z1] at e3
    have pb0 := mul_pos N.p0 N.b0
    have q1 : τ * (p * b) = 0 := by linarith
    have q2 : (1 - τ) * b = 0 := by linarith
    have q3 := (mul_eq_zero.1 q1).resolve_right pb0.ne'
    have q4 := (mul_eq_zero.1 q2).resolve_right N.b0.ne'
    linarith
  refine twoOutlinesWithOppositeTurnsAreLocallyRupert 7 1 2 x ![4, 5, 1, 6] ![0, 1, 2, 3, 4] v w inj (by decide) O (fun j => mul_nonneg (quad_pos inj O h4 j).le (co j)) w0 ?_ L
  refine near ![U 0, U 1, U 2, U 3, U 4, -V 0, -V 1, -V 2, -V 3, -V 4] w (x 5 - x 6) (fun i => ?_) fun w' h => ?_
  · have z : ∀ {t r : ℝ}, 0 ≤ t → 0 < r → 0 < t ∨ t = 0 ∧ 0 < r := fun h h' => h.lt_or_eq.imp id fun h => ⟨h.symm, h'⟩
    have m : ∀ n : ℝ³, ⟪n, x 5 - x 6⟫ = -1 → 0 < ⟪-n, x 5 - x 6⟫ := fun n h => by rw [inner_neg_left, h]; norm_num
    have m' : ∀ n : ℝ³, ⟪n, x 5 - x 6⟫ = 1 → 0 < ⟪n, x 5 - x 6⟫ := fun n h => by rw [h]; exact one_pos
    fin_cases i
    exacts [z (by change 0 ≤ ⟪U 0, w⟫; rw [hw, C.U0, z1]; linarith) (m' _ R.s1.ug), z (by change 0 ≤ ⟪U 1, w⟫; rw [hw, C.U1, z2]; linarith) (m' _ R.s2.ug),
      z (by change 0 ≤ ⟪U 2, w⟫; rw [hw, C.U2, z3]; linarith) (m' _ R.s3.ug), z (by change 0 ≤ ⟪U 3, w⟫; rw [hw, C.U3, z4]; linarith) (m' _ R.s4.ug), z (by change 0 ≤ ⟪U 4, w⟫; rw [hw, C.U4, z0]; linarith) (m' _ R.s5.ug),
      z (by change 0 ≤ ⟪-V 0, w⟫; rw [inner_neg_left, hw, C.V0, y1]; linarith) (m _ R.s1.vg), z (by change 0 ≤ ⟪-V 1, w⟫; rw [inner_neg_left, hw, C.V1, y2]; linarith) (m _ R.s2.vg),
      z (by change 0 ≤ ⟪-V 2, w⟫; rw [inner_neg_left, hw, C.V2, y3]; linarith) (m _ R.s3.vg), z (by change 0 ≤ ⟪-V 3, w⟫; rw [inner_neg_left, hw, C.V3, y4]; linarith) (m _ R.s4.vg),
      z (by change 0 ≤ ⟪-V 4, w⟫; rw [inner_neg_left, hw, C.V4, y0]; linarith) (m _ R.s5.vg)]
  · have n : ∀ {n : ℝ³}, 0 < ⟪-n, w'⟫ → ⟪n, w'⟫ < 0 := fun h => by rwa [inner_neg_left, neg_pos] at h
    have g0 : 0 < ⟪U 0, w'⟫ := h 0
    have g1 : 0 < ⟪U 1, w'⟫ := h 1
    have g2 : 0 < ⟪U 2, w'⟫ := h 2
    have g3 : 0 < ⟪U 3, w'⟫ := h 3
    have g4 : 0 < ⟪U 4, w'⟫ := h 4
    have k0 : ⟪V 0, w'⟫ < 0 := n (h 5)
    have k1 : ⟪V 1, w'⟫ < 0 := n (h 6)
    have k2 : ⟪V 2, w'⟫ < 0 := n (h 7)
    have k3 : ⟪V 3, w'⟫ < 0 := n (h 8)
    have k4 : ⟪V 4, w'⟫ < 0 := n (h 9)
    have O' : HasOutline x w' ![0, 1, 2, 3, 4] := ⟨by rintro rfl; simp at g0, all5 (sd F.a0 F.b0 (mul_neg_of_pos_of_neg g0 k0)) (sd F.a1 F.b1 (mul_neg_of_pos_of_neg g1 k1)) (sd F.a2 F.b2 (mul_neg_of_pos_of_neg g2 k2))
      (sd F.a3 F.b3 (mul_neg_of_pos_of_neg g3 k3)) (sd F.a4 F.b4 (mul_neg_of_pos_of_neg g4 k4))⟩
    have T' := (signs (k := 2) (by decide) O' 0).1 (by
      change 0 < det3 (x 1 - x 0) (x 2 - x 1) w'
      rw [f0]; exact mul_pos κp0 (by linarith [mul_pos N.c0' g1, mul_pos N.c0 (neg_pos.2 k1)]))
    exact ⟨O', fun i => mul_nonpos_of_nonpos_of_nonneg (Tv i).le (T' i).le⟩

/-- The fourth case: the outline `B P E Q`, around `A`. -/
theorem case_quad (K : Known p q r s b c b' c') (hA : 2 < l * e') (h : 2 < b' ∨ 2 < b + b' ∧ 2 < l * e + b') (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  have N := C.N
  have δ0 := half_pos C.δ0
  obtain ⟨α, β, γ, W, α0, yE, v0⟩ := view_quad N K
  obtain ⟨w0, cl⟩ := C.closure Z W
  obtain ⟨h, h1, h2, k1, k2, k3, k4, k5, k6⟩ := point_quad N.q0 N.c0 N.c0' N.b0 (K.b2 N) (mul_pos N.l0 N.e0) hA h
  obtain ⟨⟨z0, z1, -, -, z4⟩, y0, y1, -, y3, y4⟩ := values N 0 h
  have z3 := (values N 0 h).1.2.2.2.1
  have co := C.cone (τ := 0) (h := h) le_rfl zero_le_one h1.le h2.le
  obtain ⟨v, hv⟩ : ∃ v, v = pt x (-(1 - 0) + 0 * p) (-(0 * q)) (h - 0 * i) := ⟨_, rfl⟩
  rw [← hv] at co
  have U0 : 0 < ⟪U 0, v⟫ := by rw [hv, C.U0, z1]; linarith
  have U2 : 0 < ⟪U 2, v⟫ := by rw [hv, C.U2, z3]; linarith
  have U3 : ⟪U 3, v⟫ < 0 := by rw [hv, C.U3, z4]; linarith
  have U4 : ⟪U 4, v⟫ < 0 := by rw [hv, C.U4, z0]; linarith
  have V0 : 0 < ⟪V 0, v⟫ := by rw [hv, C.V0, y1]; linarith
  have V2 : 0 < ⟪V 2, v⟫ := by rw [hv, C.V2, y3]; linarith
  have V3 : ⟪V 3, v⟫ < 0 := by rw [hv, C.V3, y4]; linarith
  have V4 : ⟪V 4, v⟫ < 0 := by rw [hv, C.V4, y0]; linarith
  have O : HasOutline x v ![0, 5, 3, 6] := ⟨by rintro rfl; simp at U0, all4 (sd F.a4 F.a0 (mul_neg_of_neg_of_pos U4 U0)) (sd F.a2 F.a3 (mul_neg_of_pos_of_neg U2 U3))
    (sd F.b2 F.b3 (mul_neg_of_pos_of_neg V2 V3)) (sd F.b4 F.b0 (mul_neg_of_neg_of_pos V4 V0))⟩
  refine finish (k := 1) (by decide) F G O 3 ?_ (all4 ?_ ?_ ?_ ?_) w0 cl co L
  · change det3 (x 0 - x 6) (x 5 - x 0) v < 0
    rw [hv, tri h6 h0 h5]
    exact mul_neg_of_pos_of_neg δ0 (by linarith)
  · change 0 ≤ det3 (x 5 - x 0) (x 3 - x 5) _
    rw [tri h0 h5 C.h3]
    refine mul_nonneg δ0.le ?_
    linarith [mul_nonneg N.t0 (neg_nonneg.2 W.u0), mul_nonneg α0 (mul_pos N.l0 N.a0).le, congrArg (α * ·) N.E1]
  · change 0 ≤ det3 (x 3 - x 5) (x 6 - x 3) _
    rw [tri h5 C.h3 h6]
    exact mul_nonneg δ0.le (by linarith)
  · change 0 ≤ det3 (x 6 - x 3) (x 0 - x 6) _
    rw [tri C.h3 h6 h0]
    refine mul_nonneg δ0.le ?_
    linarith [congrArg (t * ·) v0, mul_nonneg α0 (mul_pos N.l0 N.a0').le, congrArg (α * ·) N.E2]
  · change 0 ≤ det3 (x 0 - x 6) (x 5 - x 0) _
    rw [tri h6 h0 h5]
    exact mul_nonneg δ0.le (by linarith)

/-! ### All cases -/

omit C Z in
/-- `BipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert` for the edge from `B` to `Q`. -/
theorem edge_b (q0 : 0 < br (x 5) (x 6) (x 4) (x 1 - x 6)) (h1 : 0 < ⟪U 1, x 6 - x 0⟫) (h3 : 0 < ⟪U 3, x 6 - x 0⟫) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  have F' := F.swap.rot.rot.rot
  refine names (y := fun i => x (τ (σ (σ (σ i))))) (fun i => τ (σ (σ (σ i)))) (by decide) rfl ?_
  refine bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert _ _ _ F'.a0 F'.a1 F'.b0 F'.b1 F'.b2 F'.b4 ?_ h1 h3 L
  change 0 ≤ det3 (x 6 - x 4) (x 5 - x 4) (x 0 - x 4) * det3 (x 6 - x 4) (x 5 - x 4) (x 1 - x 4)
  have e : ∀ i : Fin 7, det3 (x 6 - x 4) (x 5 - x 4) (x i - x 4) = br (x 5) (x 6) (x 4) (x i - x 6) := fun i => by simp only [br, det3, PiLp.sub_apply]; ring
  rw [e, e]; exact mul_nonneg G.o5.le q0.le

theorem all_cases (P : b * c' ≤ b' * c) (rp : r < p) (W : (p * s + q * r) * c' < b' * (p - r))
    (nD : ¬ ∃ z, Cell (U 1) (U 2) (U 3) (U 4) (U 0) (V 1) (V 2) (V 3) (V 4) (V 0) z) (nL : ¬ CentersOfABipyramid.Lab (V 3) (U 3) (U 4) (V 0) (x 5 - x 1) (x 2 - x 1)) (L : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => L (x i)) := by
  have N := C.N
  rcases lt_or_ge 2 (p * c) with T | T
  · have e1 : x 6 - x 0 = pt x (0 - 0) (0 - 1) (0 - 1) := diff h6 h0
    refine edge_b F G ?_ ?_ ?_ L
    · rw [C.h1, br_pt, br_self, mul_zero, zero_add]; exact mul_pos N.q0 C.δ0
    · rw [e1, C.U1]; linarith
    · rw [e1, C.U3]; linarith [N.cA, mul_pos N.r0 N.d0, mul_nonneg N.t0 N.e0.le]
  have K : Known p q r s b c b' c' := ⟨P, rp, W, T⟩
  rcases lt_or_ge 2 ((p * s + q * r) * d') with hC | hC
  · have e1 : x 5 - x 1 = pt x (-(1 - 1) + 1 * p) (-(1 * q)) (1 - 1 * i) := by rw [diff h5 C.h1]; congr 1 <;> ring
    obtain ⟨-, y0, -, -, y3, -⟩ := values N 1 1
    refine bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert x U V F.a0 F.a1 F.b0 F.b1 F.b2 F.b4 ?_ ?_ ?_ L
    · change 0 ≤ det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0)
      rw [o_eq, o_eq, neg_mul_neg]
      refine mul_nonneg G.o1.le ?_
      rw [C.h2, br_pt, br_self, br_anti]
      linarith [mul_pos N.r0 C.δ0]
    · rw [e1, C.V2, y3]; linarith
    · rw [e1, C.V4, y0]; linarith [K.pb N]
  rcases lt_or_ge (a' * (b' + (b + q * c) - 2)) (b' * (2 - p * c)) with h1 | h1
  · exact ((label N K h1).elim (fun h => nD (C.cenD h)) fun h => nL (C.lab h)).elim
  rcases le_or_gt ((b + q * c) * (2 - p * c)) ((a - p * c) * (b' + (b + q * c) - 2)) with h2 | h2
  · exact case_w F G C Z K hC h1 h2 L
  rcases le_or_gt (l * e') 2 with hA | hA
  · exact case_ring F G C Z K hC hA h1 h2 L
  by_cases h : 2 < b' ∨ 2 < b + b' ∧ 2 < l * e + b'
  · exact case_quad F G C Z K hA h L
  · rw [not_or, not_lt, not_and_or, not_lt, not_lt] at h
    refine (nD (C.cenD (last N K h1 h2 hA h.1 (h.2.imp_left fun h => ?_)))).elim
    linarith [N.C1, N.C2, mul_nonneg N.p0.le (sub_nonneg.2 h)]

end

/-! ### The exchange of the apexes -/

/-- The conditions with normalized normals, where `B` is the vertex `0`. -/
structure Hyp (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop where
  F : Faces x U V
  G : Good x U V
  Z : ∃ z, Cell (U 4) (U 0) (U 1) (U 2) (U 3) (V 4) (V 0) (V 1) (V 2) (V 3) z
  t : 0 ≤ br (x 5) (x 6) (x 0) (x 3 - x 6)
  q : 0 < br (x 5) (x 6) (x 4) (x 1 - x 6)
  s : 0 < br (x 5) (x 6) (x 2) (x 4 - x 6)
  rp : ⟪U 1, x 0 - x 6⟫ + ⟪V 1, x 0 - x 6⟫ < 0
  w : ⟪V 4, x 1 - x 2⟫ < 0 ∨ ⟪U 4, x 1 - x 2⟫ < 0 ∨ 0 < ⟪V 3, x 1 - x 2⟫ ∨ 0 < ⟪U 3, x 1 - x 2⟫
  nD : ¬ ∃ z, Cell (U 1) (U 2) (U 3) (U 4) (U 0) (V 1) (V 2) (V 3) (V 4) (V 0) z
  n1 : ¬ CentersOfABipyramid.Lab (V 3) (U 3) (U 4) (V 0) (x 5 - x 1) (x 2 - x 1)
  n2 : ¬ CentersOfABipyramid.Lab (U 3) (V 3) (V 4) (U 0) (x 6 - x 1) (x 2 - x 1)

theorem Hyp.flip (H : Hyp x U V) : Hyp (fun i => -x (τ i)) (fun i => -V i) (fun i => -U i) := by
  have o : ∀ X Y : ℝ³, br (-x 6) (-x 5) (-X) (-Y - -x 5) = br (x 5) (x 6) X (Y - x 6) := fun X Y => by simp only [br, det3, PiLp.sub_apply, PiLp.neg_apply]; ring
  have n : ∀ n z : ℝ³, ⟪-n, -z⟫ = ⟪n, z⟫ := fun n z => inner_neg_neg n z
  have m : ∀ n z : ℝ³, ⟪-n, z⟫ = ⟪n, -z⟫ := fun n z => by rw [inner_neg_left, inner_neg_right]
  have lab : ∀ {n0 n1 n2 n3 X Y Z : ℝ³}, CentersOfABipyramid.Lab (-n0) (-n1) (-n2) (-n3) (-X - -Y) (-Z - -Y) → CentersOfABipyramid.Lab n0 n1 n2 n3 (X - Y) (Z - Y) := fun {n0 n1 n2 n3 X Y Z} ⟨r, r0, h⟩ => by
    rw [show r • (-X - -Y) - (-Z - -Y) = -(r • (X - Y) - (Z - Y)) by module, n, n, n, n] at h
    exact ⟨r, r0, h⟩
  obtain ⟨z, Z⟩ := H.Z
  refine ⟨H.F.swap.neg, H.G.reflect, ⟨-z, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun h => H.n2 (lab h), fun h => H.n1 (lab h)⟩
  · constructor <;> rw [n]
    exacts [Z.a', Z.b', Z.c', Z.d', Z.e', Z.a, Z.b, Z.c, Z.d, Z.e]
  · change 0 ≤ br (-x 6) (-x 5) (-x 0) (-x 3 - -x 5)
    rw [o]; exact H.t
  · change 0 < br (-x 6) (-x 5) (-x 4) (-x 1 - -x 5)
    rw [o]; exact H.q
  · change 0 < br (-x 6) (-x 5) (-x 2) (-x 4 - -x 5)
    rw [o]; exact H.s
  · change ⟪-V 1, -x 0 - -x 5⟫ + ⟪-U 1, -x 0 - -x 5⟫ < 0
    have R := H.G
    rw [nn, nn, sp _ _ _ (x 6), sp (U 1) _ _ (x 6), R.s2.vg, R.s2.ug]; linarith [H.rp]
  · change ⟪-U 4, -x 1 - -x 2⟫ < 0 ∨ ⟪-V 4, -x 1 - -x 2⟫ < 0 ∨ 0 < ⟪-U 3, -x 1 - -x 2⟫ ∨ 0 < ⟪-V 3, -x 1 - -x 2⟫
    rw [nn, nn, nn, nn]
    rcases H.w with h | h | h | h
    exacts [.inr (.inl h), .inl h, .inr (.inr (.inr h)), .inr (.inr (.inl h))]
  · rintro ⟨z, K⟩
    refine H.nD ⟨-z, ?_⟩
    constructor <;> rw [← m]
    exacts [K.a', K.b', K.c', K.d', K.e', K.a, K.b, K.c, K.d, K.e]

theorem Hyp.loc_of (H : Hyp x U V) (P : (1 - ⟪U 0, x 4 - x 6⟫) * -⟪V 1, x 0 - x 6⟫ ≤ -⟪V 0, x 4 - x 6⟫ * (1 - ⟪U 1, x 0 - x 6⟫)) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  obtain ⟨p, q, r, s, t, l, i, j, k, a, b, c, d, e, a', b', c', d', e', C⟩ := chart H.G H.t H.q H.s
  have N := C.N
  obtain ⟨z, Z⟩ := H.Z
  rw [h4, h0, C.U0, C.V1, C.V0, C.U1] at P
  have P : b * c' ≤ b' * c := by
    refine le_of_mul_le_mul_left (a := p) ?_ N.p0
    linarith
  have rp : r < p := by
    have h := H.rp
    rw [h0, C.U1, C.V1] at h
    have h' := mul_pos N.D0 (show 0 < p * c + p * c' - 2 by linarith)
    linarith [congrArg (p * ·) N.D1, congrArg (p * ·) N.D2, congrArg (r * ·) N.C1, congrArg (r * ·) N.C2]
  obtain ⟨b1, b2⟩ := below N rp
  have pr := sub_pos.2 rp
  have key : (p * s + q * r) * c < b * (p - r) → (p * s + q * r) * c' < b' * (p - r) := fun h => by
    refine lt_of_mul_lt_mul_left (a := b) ?_ N.b0.le
    linarith [mul_pos N.b0' (sub_pos.2 h), mul_nonneg N.D0.le (sub_nonneg.2 P)]
  have W : (p * s + q * r) * c' < b' * (p - r) := by
    have h := H.w
    rw [diff C.h1 C.h2, C.V4, C.U4, C.V3, C.U3] at h
    rcases h with h | h | h | h
    · linarith [N.C2, N.D2]
    · exact key (by linarith [N.C1, N.D1])
    · linarith [N.C2, N.D4]
    · linarith [N.C1, N.D3]
  exact all_cases H.F H.G C Z P rp W H.nD H.n1 L

theorem Hyp.loc (H : Hyp x U V) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  rcases le_total ((1 - ⟪U 0, x 4 - x 6⟫) * -⟪V 1, x 0 - x 6⟫) (-⟪V 0, x 4 - x 6⟫ * (1 - ⟪U 1, x 0 - x 6⟫)) with P | P
  · exact H.loc_of P L
  · refine of_swap L (of_neg L fun L => H.flip.loc_of ?_ L)
    change (1 - ⟪-V 0, -x 4 - -x 5⟫) * -⟪-U 1, -x 0 - -x 5⟫ ≤ -⟪-U 0, -x 4 - -x 5⟫ * (1 - ⟪-V 1, -x 0 - -x 5⟫)
    have R := H.G
    rw [nn, nn, nn, nn, sp (V 0) _ _ (x 6), sp (U 1) _ _ (x 6), sp (U 0) _ _ (x 6), sp (V 1) _ _ (x 6), R.s1.vg, R.s2.ug, R.s1.ug, R.s2.vg]
    linarith

/-! ### The conditions without normalized normals -/

/-- The conditions, where `B` is the vertex `0`. `D` and `E` do not have an outline. -/
structure Pre (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop where
  t : O x 0 4 * O x 0 3 ≤ 0
  q : 0 < O x 4 0 * O x 4 1
  s : 0 < O x 4 3 * O x 4 2
  w : ⟪V 4, x 1 - x 2⟫ < 0 ∨ ⟪U 4, x 1 - x 2⟫ < 0 ∨ 0 < ⟪V 3, x 1 - x 2⟫ ∨ 0 < ⟪U 3, x 1 - x 2⟫
  nD : ¬ ∃ u, Cen x 1 3 5 6 u
  nE : ¬ ∃ u, Cen x 2 4 5 6 u
  n1 : ¬ CentersOfABipyramid.Lab (V 3) (U 3) (U 4) (V 0) (x 5 - x 1) (x 2 - x 1)
  n2 : ¬ CentersOfABipyramid.Lab (U 3) (V 3) (V 4) (U 0) (x 6 - x 1) (x 2 - x 1)

theorem lab_smul {n0 n1 n2 n3 X Y : ℝ³} {m0 m1 m2 m3 : ℝ} (h0 : 0 < m0) (h1 : 0 < m1) (h2 : 0 < m2) (h3 : 0 < m3) (h : CentersOfABipyramid.Lab (m0 • n0) (m1 • n1) (m2 • n2) (m3 • n3) X Y) :
    CentersOfABipyramid.Lab n0 n1 n2 n3 X Y := by
  obtain ⟨r, r0, k0, k1, k2, k3⟩ := h
  rw [real_inner_smul_left] at k0 k1 k2 k3
  exact ⟨r, r0, (mul_eq_zero.1 k0).resolve_left h0.ne', neg_of_mul_neg_right k1 h1.le, pos_of_mul_pos_right k2 h2.le, pos_of_mul_pos_right k3 h3.le⟩

theorem Pre.scale {m m' : Fin 5 → ℝ} (h : ∀ i, 0 < m i) (h' : ∀ i, 0 < m' i) (H : Pre x U V) : Pre x (fun i => m i • U i) fun i => m' i • V i :=
  ⟨H.t, H.q, H.s, H.w.imp (neg_sm (h' 4)) (Or.imp (neg_sm (h 4)) (Or.imp (pos_sm (h' 3)) (pos_sm (h 3)))), H.nD, H.nE, fun k => H.n1 (lab_smul (h' 3) (h 3) (h 4) (h' 0) k),
    fun k => H.n2 (lab_smul (h 3) (h' 3) (h' 4) (h 0) k)⟩

theorem cen_neg {i j : Fin 7} (h : ∃ u, Cen (fun i => -x i) i j 5 6 u) : ∃ u, Cen x i j 5 6 u := by
  obtain ⟨u, C⟩ := h
  have := cen_of (outline_map (LinearEquiv.neg ℝ) (outline_of C))
  simp only [LinearEquiv.neg_apply, neg_neg] at this
  exact ⟨_, this⟩

theorem Pre.neg (H : Pre x U V) : Pre (fun i => -x i) (fun i => -U i) fun i => -V i := by
  have lab : ∀ {n0 n1 n2 n3 X Y Z : ℝ³}, CentersOfABipyramid.Lab (-n0) (-n1) (-n2) (-n3) (-X - -Y) (-Z - -Y) → CentersOfABipyramid.Lab n0 n1 n2 n3 (X - Y) (Z - Y) := fun {n0 n1 n2 n3 X Y Z} ⟨r, r0, h⟩ => by
    rw [show r • (-X - -Y) - (-Z - -Y) = -(r • (X - Y) - (Z - Y)) by module, inner_neg_neg, inner_neg_neg, inner_neg_neg, inner_neg_neg] at h
    exact ⟨r, r0, h⟩
  refine ⟨?_, ?_, ?_, ?_, fun h => H.nD (cen_neg h), fun h => H.nE (cen_neg h), fun h => H.n1 (lab h), fun h => H.n2 (lab h)⟩
  · rw [O_neg, O_neg, neg_mul_neg]; exact H.t
  · rw [O_neg, O_neg, neg_mul_neg]; exact H.q
  · rw [O_neg, O_neg, neg_mul_neg]; exact H.s
  · rw [nn, nn, nn, nn]; exact H.w

theorem Pre.hyp (H : Pre x U V) (F : Faces x U V) (G : Good x U V) : Hyp x U V := by
  have R := G
  have t : 0 ≤ br (x 5) (x 6) (x 0) (x 3 - x 6) := Good.bad R.o5 H.t
  obtain ⟨z, K⟩ | ⟨m, -, -, K⟩ := R.rot.rot.rot.mirror.next (by rwa [br_flip'])
  · exact (H.nE ⟨z, F.cen3 K.mirror⟩).elim
  have q : 0 < br (x 5) (x 6) (x 4) (x 1 - x 6) := by
    have h := H.q
    rw [O, O, o_eq, o_eq, neg_mul_neg] at h
    exact pos_of_mul_pos_right h R.o5.le
  have s : 0 < br (x 5) (x 6) (x 2) (x 4 - x 6) := by
    have h := H.s
    rw [O, O, o_eq, o_eq, neg_mul_neg, br_anti (x 4), br_anti (x 4) (x 2), neg_mul_neg] at h
    exact pos_of_mul_pos_right h R.o4.le
  refine ⟨F, G, ⟨_, K.mirror⟩, t, q, s, ?_, H.w, fun ⟨z, K⟩ => H.nD ⟨z, F.cen2 K⟩, H.n1, H.n2⟩
  have k1 := K.e
  have k2 := K.e'
  rw [CentersOfABipyramid.view_inner, sp _ _ _ (x 6), sp _ (x 0) _ (x 6), sub_self, inner_zero_right] at k1 k2
  rw [R.s2.vg] at k1
  rw [R.s2.ug] at k2
  linarith

theorem Pre.loc (H : Pre x U V) (F : Faces x U V) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) :=
  normalize (H := Pre) (fun h h' H => H.scale h h') (fun H => H.neg) (fun F G H L => (H.hyp F G).loc L) F H L

/-! ### The symmetries of the pentagon -/

/-- The conditions at the vertex `k`: There is a wrong order, and none of the four views exists. -/
structure At (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (k : Fin 5) : Prop where
  w : ⟪V k, x (Fin.castAdd 2 (k + 2)) - x (Fin.castAdd 2 (k + 3))⟫ < 0 ∨ ⟪U k, x (Fin.castAdd 2 (k + 2)) - x (Fin.castAdd 2 (k + 3))⟫ < 0 ∨
    0 < ⟪V (k + 4), x (Fin.castAdd 2 (k + 2)) - x (Fin.castAdd 2 (k + 3))⟫ ∨ 0 < ⟪U (k + 4), x (Fin.castAdd 2 (k + 2)) - x (Fin.castAdd 2 (k + 3))⟫
  n1 : ¬ CentersOfABipyramid.Lab (U (k + 2)) (V (k + 2)) (V (k + 3)) (U (k + 4)) (x 6 - x (Fin.castAdd 2 k)) (x (Fin.castAdd 2 (k + 1)) - x (Fin.castAdd 2 k))
  n2 : ¬ CentersOfABipyramid.Lab (V (k + 2)) (U (k + 2)) (U (k + 3)) (V (k + 4)) (x 5 - x (Fin.castAdd 2 k)) (x (Fin.castAdd 2 (k + 1)) - x (Fin.castAdd 2 k))
  n3 : ¬ CentersOfABipyramid.Lab (U (k + 2)) (V (k + 2)) (V (k + 1)) (U k) (x 6 - x (Fin.castAdd 2 k)) (x (Fin.castAdd 2 (k + 4)) - x (Fin.castAdd 2 k))
  n4 : ¬ CentersOfABipyramid.Lab (V (k + 2)) (U (k + 2)) (U (k + 1)) (V k) (x 5 - x (Fin.castAdd 2 k)) (x (Fin.castAdd 2 (k + 4)) - x (Fin.castAdd 2 k))

/-- The rotation of the pentagon by one step. -/
def ς : Fin 7 → Fin 7 := ![1, 2, 3, 4, 0, 5, 6]
/-- The other direction of the rotation. -/
def ς' : Fin 7 → Fin 7 := ![4, 0, 1, 2, 3, 5, 6]

theorem step_faces (F : Faces x U V) : Faces (fun i => x (ς i)) (fun i => U (i + 1)) (fun i => V (i + 1)) :=
  ⟨rename F.a1 ς (by decide), rename F.a2 ς (by decide), rename F.a3 ς (by decide), rename F.a4 ς (by decide), rename F.a0 ς (by decide),
    rename F.b1 ς (by decide), rename F.b2 ς (by decide), rename F.b3 ς (by decide), rename F.b4 ς (by decide), rename F.b0 ς (by decide)⟩

theorem step_loc (h : ∀ L : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => L (x (ς i)))) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := names ς (by decide) rfl (h L)

theorem cen_step {i j : Fin 7} (h : ∃ u, Cen (fun i => x (ς i)) i j 5 6 u) : ∃ u, Cen x (ς i) (ς j) 5 6 u := by
  obtain ⟨u, C⟩ := h
  exact ⟨u, back (σ := ς) (σ' := ς') (by decide) (by decide) C⟩

theorem step_cen {i j : Fin 7} (h : ∃ u, Cen x (ς i) (ς j) 5 6 u) : ∃ u, Cen (fun i => x (ς i)) i j 5 6 u := by
  obtain ⟨u, C⟩ := h
  exact ⟨u, Cen.comp (σ := ς) (b := i) (d := j) (p := 5) (q := 6) (by decide) C⟩

theorem At.step {k : Fin 5} (A : At x U V (k + 1)) : At (fun i => x (ς i)) (fun i => U (i + 1)) (fun i => V (i + 1)) k := by
  fin_cases k <;> exact ⟨A.w, A.n1, A.n2, A.n3, A.n4⟩

theorem At.mirror {k : Fin 5} (A : At x U V (-k)) : At (fun i => x (ρ i)) ![U 4, U 3, U 2, U 1, U 0] ![V 4, V 3, V 2, V 1, V 0] k := by
  have n : ∀ {n X Y : ℝ³}, ⟪n, X - Y⟫ < 0 → 0 < ⟪n, Y - X⟫ := fun h => by rw [← neg_sub, inner_neg_right]; exact neg_pos.2 h
  have p : ∀ {n X Y : ℝ³}, 0 < ⟪n, X - Y⟫ → ⟪n, Y - X⟫ < 0 := fun h => by rw [← neg_sub, inner_neg_right]; exact neg_neg_of_pos h
  have w := A.w
  fin_cases k <;> exact ⟨by
    rcases w with h | h | h | h
    exacts [.inr (.inr (.inl (n h))), .inr (.inr (.inr (n h))), .inl (p h), .inr (.inl (p h))], A.n3, A.n4, A.n1, A.n2⟩

/-- The outlines around `4` and `1` do not both occur. -/
theorem At.pair (A : At x U V 0) (F : Faces x U V) (o1 : 0 < O x 0 1 * O x 0 2) (o4 : 0 < O x 0 4 * O x 0 3) (h : ∃ u, Cen x 3 0 5 6 u) (h' : ∃ u, Cen x 0 2 5 6 u) : False := by
  obtain ⟨u, C⟩ := h
  obtain ⟨u', C'⟩ := h'
  exact CentersOfABipyramid.Bal.pair ⟨F.a0, F.a1, F.a2, F.a3, F.a4, F.b0, F.b1, F.b2, F.b3, F.b4, o1, o4⟩ C C' A.w A.n1 A.n2 A.n3 A.n4

/-- The other description of a wide angle. -/
theorem wide_flip (F : Faces x U V) : O x 1 0 * O x 1 4 ≤ 0 ↔ O x 4 0 * O x 4 1 ≤ 0 := by
  have key : ∀ {x U V}, Good x U V → (O x 1 0 * O x 1 4 ≤ 0 ↔ O x 4 0 * O x 4 1 ≤ 0) := fun {x U V} G => by
    rw [O, O, O, O, o_eq, o_eq, o_eq, o_eq, neg_mul_neg, neg_mul_neg, br_anti (x 1) (x 0), br_anti (x 4) (x 1)]
    have o1 := G.o1
    have o5 := G.o5
    constructor <;> intro h <;> by_contra! k
    · have := neg_of_mul_neg_right (show br (x 5) (x 6) (x 4) (x 0 - x 6) * br (x 5) (x 6) (x 1) (x 4 - x 6) < 0 by linarith) o5.le
      linarith [mul_pos o1 (neg_pos.2 this)]
    · have := neg_of_mul_neg_right (show br (x 5) (x 6) (x 0) (x 1 - x 6) * br (x 5) (x 6) (x 1) (x 4 - x 6) < 0 by linarith) o1.le
      linarith [mul_pos o5 (neg_pos.2 this)]
  obtain ⟨U', V', -, G⟩ | ⟨U', V', -, G⟩ := F.ring
  · exact key G
  · have := key G
    rwa [O_swap 1 0, O_swap 1 4, O_swap 4 0, O_swap 4 1, neg_mul_neg, neg_mul_neg] at this

/-- The vertices `2` and `3` are balanced. -/
theorem balanced (F : Faces x U V) (h : O x 1 0 * O x 1 4 ≤ 0) (b1 : 0 < O x 0 1 * O x 0 2) (b4 : 0 < O x 0 4 * O x 0 3) :
    (0 < O x 2 3 * O x 2 4 ∧ 0 < O x 2 1 * O x 2 0) ∧ 0 < O x 3 4 * O x 3 0 ∧ 0 < O x 3 2 * O x 3 1 := by
  have key : ∀ {x U V}, Good x U V → O x 1 0 * O x 1 4 ≤ 0 → 0 < O x 0 1 * O x 0 2 → 0 < O x 0 4 * O x 0 3 →
      (0 < O x 2 3 * O x 2 4 ∧ 0 < O x 2 1 * O x 2 0) ∧ 0 < O x 3 4 * O x 3 0 ∧ 0 < O x 3 2 * O x 3 1 := fun {x U V} G h b1 b4 => by
    have R := G
    have t : 0 ≤ br (x 5) (x 6) (x 1) (x 4 - x 6) := Good.bad R.o1 h
    have h24 : 0 < br (x 5) (x 6) (x 2) (x 4 - x 6) := R.rot.rot.rot.rot.wide t
    have h13 : 0 < br (x 5) (x 6) (x 1) (x 3 - x 6) := by
      have := R.rot.rot.rot.rot.mirror.wide (by rwa [br_flip'])
      rwa [br_flip'] at this
    rw [O, O, o_eq, o_eq, neg_mul_neg] at b1
    rw [O, O, o_eq, o_eq, neg_mul_neg, br_anti (x 0), br_anti (x 0) (x 3), neg_mul_neg] at b4
    have h02 := pos_of_mul_pos_right b1 R.o1.le
    have h30 := pos_of_mul_pos_right b4 R.o5.le
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [O, O, o_eq, o_eq, neg_mul_neg]
    · exact mul_pos R.o3 h24
    · rw [br_anti (x 2), br_anti (x 2) (x 0), neg_mul_neg]; exact mul_pos R.o2 h02
    · exact mul_pos R.o4 h30
    · rw [br_anti (x 3), br_anti (x 3) (x 1), neg_mul_neg]; exact mul_pos R.o3 h13
  obtain ⟨U', V', -, G⟩ | ⟨U', V', -, G⟩ := F.ring
  · exact key G h b1 b4
  · have := key G (by rwa [O_swap 1 0, O_swap 1 4, neg_mul_neg]) (by rwa [O_swap 0 1, O_swap 0 2, neg_mul_neg]) (by rwa [O_swap 0 4, O_swap 0 3, neg_mul_neg])
    rwa [O_swap 2 3, O_swap 2 4, O_swap 2 1, O_swap 2 0, O_swap 3 4, O_swap 3 0, O_swap 3 2, O_swap 3 1, neg_mul_neg, neg_mul_neg, neg_mul_neg, neg_mul_neg] at this

/-- The case in which there is no outline around `4`. -/
theorem three_of (F : Faces x U V) (h : O x 1 0 * O x 1 4 ≤ 0) (b1 : 0 < O x 0 1 * O x 0 2) (b4 : 0 < O x 0 4 * O x 0 3) (A0 : At x U V 0) (A2 : At x U V 2)
    (nE : ¬ ∃ u, Cen x 3 0 5 6 u) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := balanced F h b1 b4
  have cB : ∃ u, Cen x 0 2 5 6 u := (F.next h).resolve_right fun ⟨s, _, _, C⟩ => nE ⟨_, C⟩
  have nD : ¬ ∃ u, Cen x 2 4 5 6 u := fun cD => by
    have a : At (fun i => x (ς i)) (fun i => U (i + 1)) (fun i => V (i + 1)) 1 := At.step (k := 1) A2
    have a' := At.step (k := 0) a
    have c1 := step_cen (i := 4) (j := 1) cB
    have c2 := step_cen (i := 1) (j := 3) cD
    have c1' := step_cen (x := fun i => x (ς i)) (i := 3) (j := 0) c1
    have c2' := step_cen (x := fun i => x (ς i)) (i := 0) (j := 2) c2
    exact a'.pair (step_faces (step_faces F)) h1 h2 c1' c2'
  have nD' : ¬ ∃ u, Cen (fun i => x (ς i)) 1 3 5 6 u := fun c => nD (cen_step c)
  have nE' : ¬ ∃ u, Cen (fun i => x (ς i)) 2 4 5 6 u := fun c => nE (cen_step c)
  have H : Pre (fun i => x (ς i)) (fun i => U (i + 1)) fun i => V (i + 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact h
    · exact b1
    · exact b4
    · exact A0.w
    · exact nD'
    · exact nE'
    · exact A2.n2
    · exact A2.n1
  exact step_loc (H.loc (step_faces F)) L

/-- The angle at `0` is wide, and `0` is balanced. -/
theorem three (F : Faces x U V) (h : O x 1 0 * O x 1 4 ≤ 0) (b1 : 0 < O x 0 1 * O x 0 2) (b4 : 0 < O x 0 4 * O x 0 3) (A0 : At x U V 0) (A2 : At x U V 2) (A3 : At x U V 3)
    (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  by_cases nE : ∃ u, Cen x 3 0 5 6 u
  · refine of_mirror L (three_of F.mirror ((wide_flip F).1 h) b4 b1 (At.mirror (k := 0) A0) (At.mirror (k := 2) A3) (fun ⟨u, C⟩ => A0.pair F b1 b4 nE ⟨u, (back ρρ ρρ C).flip⟩) L)
  · exact three_of F h b1 b4 A0 A2 nE L

/-- The vertex `k` is balanced. -/
def Balanced (x : Fin 7 → ℝ³) (k : Fin 5) : Prop :=
  0 < O x (Fin.castAdd 2 k) (Fin.castAdd 2 (k + 1)) * O x (Fin.castAdd 2 k) (Fin.castAdd 2 (k + 2)) ∧ 0 < O x (Fin.castAdd 2 k) (Fin.castAdd 2 (k + 4)) * O x (Fin.castAdd 2 k) (Fin.castAdd 2 (k + 3))

/-- The angles at `0` and `1` are wide. -/
theorem two_wide (F : Faces x U V) (h : O x 1 0 * O x 1 4 ≤ 0) (h' : O x 0 1 * O x 0 2 ≤ 0) (A : Balanced x 3 → At x U V 3) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  have F1 := step_faces F
  have F3 := step_faces (step_faces F1)
  have k1 : O x 4 0 * O x 4 1 ≤ 0 := (wide_flip F).1 h
  have k2 : O x 2 1 * O x 2 0 ≤ 0 := (wide_flip F1).2 h'
  have B := F3.bal k1 k2
  have A' := At.step (k := 0) (At.step (k := 1) (At.step (k := 2) (A ⟨B.o1, B.o4⟩)))
  refine step_loc (step_loc (step_loc fun L => ?_)) L
  by_cases n : ∃ u, Cen (fun i => x (ς (ς (ς i)))) 3 0 5 6 u
  · refine of_mirror L (Faces.missing F3.mirror k2 k1 (fun ⟨u, C⟩ => A'.pair F3 B.o1 B.o4 n ⟨u, (back (x := fun i => x (ς (ς (ς i)))) ρρ ρρ C).flip⟩) L)
  · exact Faces.missing F3 k1 k2 n L

theorem wide_zero (F : Faces x U V) (h : O x 1 0 * O x 1 4 ≤ 0) (A : ∀ k, Balanced x k → At x U V k) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  rcases le_or_gt (O x 0 1 * O x 0 2) 0 with b1 | b1
  · exact two_wide F h b1 (A 3) L
  rcases le_or_gt (O x 0 4 * O x 0 3) 0 with b4 | b4
  · exact of_mirror L (two_wide F.mirror ((wide_flip F).1 h) b4 (fun B => At.mirror (k := 3) (A 2 ⟨B.2, B.1⟩)) L)
  · obtain ⟨h2, h3⟩ := balanced F h b1 b4
    exact three F h b1 b4 (A 0 ⟨b1, b4⟩) (A 2 h2) (A 3 h3) L

/-- The angle at `k` is wide. -/
def Wide (x : Fin 7 → ℝ³) (k : Fin 5) : Prop :=
  O x (Fin.castAdd 2 (k + 1)) (Fin.castAdd 2 k) * O x (Fin.castAdd 2 (k + 1)) (Fin.castAdd 2 (k + 4)) ≤ 0

theorem wide_all (k : Fin 5) : ∀ {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}, Faces x U V → Wide x k → (∀ k, Balanced x k → At x U V k) → ∀ L : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => L (x i)) := by
  have key : ∀ k : Fin 5, (∀ {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}, Faces x U V → Wide x k → (∀ k, Balanced x k → At x U V k) → ∀ L : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => L (x i))) →
      ∀ {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}, Faces x U V → Wide x (k + 1) → (∀ k, Balanced x k → At x U V k) → ∀ L : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => L (x i)) :=
    fun k ih {x U V} F W A => step_loc (ih (step_faces F) (by fin_cases k <;> exact W) fun j B => At.step (A (j + 1) (by fin_cases j <;> exact B)))
  have h0 : ∀ {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}, Faces x U V → Wide x 0 → (∀ k, Balanced x k → At x U V k) → ∀ L : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun i => L (x i)) := wide_zero
  have h1 := @key 0 @h0
  have h2 := @key 1 @h1
  have h3 := @key 2 @h2
  fin_cases k
  exacts [@h0, @h1, @h2, @h3, @key 3 @h3]

/-- The condition at the side from `k` to `k + 1` in `Balanced` is not true. -/
def Unbal (x : Fin 7 → ℝ³) (k : Fin 5) : Prop :=
  O x (Fin.castAdd 2 k) (Fin.castAdd 2 (k + 1)) * O x (Fin.castAdd 2 k) (Fin.castAdd 2 (k + 2)) ≤ 0

theorem unbal_step {k : Fin 5} (h : Unbal x (k + 1)) : Unbal (fun i => x (ς i)) k := by fin_cases k <;> exact h

theorem wide_step {k : Fin 5} (h : Wide (fun i => x (ς i)) k) : Wide x (k + 1) := by fin_cases k <;> exact h

theorem wide_next (k : Fin 5) : ∀ {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}, Faces x U V → Unbal x k → Wide x (k + 1) := by
  have h4 : ∀ {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}, Faces x U V → Unbal x 4 → Wide x 0 := fun F h => (wide_flip F).2 h
  have key : ∀ k : Fin 5, (∀ {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}, Faces x U V → Unbal x (k + 1) → Wide x (k + 2)) →
      ∀ {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}, Faces x U V → Unbal x (k + 2) → Wide x (k + 3) := fun k ih {x U V} F h => by
    have h' : Unbal x (k + 1 + 1) := by rwa [add_assoc, show (1 : Fin 5) + 1 = 2 from rfl]
    have := wide_step (ih (step_faces F) (unbal_step h'))
    rwa [add_assoc, show (2 : Fin 5) + 1 = 3 from rfl] at this
  have h0 := @key 3 @h4
  have h1 := @key 4 @h0
  have h2 := @key 0 @h1
  have h3 := @key 1 @h2
  fin_cases k
  exacts [@h0, @h1, @h2, @h3, @h4]

/-- An unbalanced vertex is next to a wide angle. -/
theorem wide_of_not (F : Faces x U V) (k : Fin 5) (h : ¬ Balanced x k) : ∃ j, Wide x j := by
  rw [Balanced, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · exact ⟨_, wide_next k F h⟩
  · exact ⟨k + 4, by fin_cases k <;> exact h⟩

/-! ### The theorems -/

theorem faces_of (hU : ∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} (U i)) (hV : ∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} (V i)) : Faces x U V :=
  ⟨rename (hU 0) id (by decide), rename (hU 1) id (by decide), rename (hU 2) id (by decide), rename (hU 3) id (by decide), rename (hU 4) id (by decide),
    rename (hV 0) id (by decide), rename (hV 1) id (by decide), rename (hV 2) id (by decide), rename (hV 3) id (by decide), rename (hV 4) id (by decide)⟩

theorem _root_.MinimalityExtra.bipyramidWithAnUnbalancedVertexIsLocallyRupert : BipyramidWithAnUnbalancedVertexIsLocallyRupert := by
  intro x U V hU hV y o b ⟨k, hk⟩ hw hn L
  have F := faces_of hU hV
  obtain ⟨j, W⟩ := wide_of_not F k hk
  exact wide_all j F W (fun k B => ⟨hw k B, fun ⟨r, r0, h⟩ => (hn k B r r0).1 h, fun ⟨r, r0, h⟩ => (hn k B r r0).2.1 h, fun ⟨r, r0, h⟩ => (hn k B r r0).2.2.1 h, fun ⟨r, r0, h⟩ => (hn k B r r0).2.2.2 h⟩) L

theorem _root_.MinimalityExtra.bipyramidWithThreeBalancedVerticesIsLocallyRupert : BipyramidWithThreeBalancedVerticesIsLocallyRupert := by
  intro x U V hU hV y o h b1 b4 hw hn L
  have A : ∀ k : Fin 5, k ≠ 1 → k ≠ 4 → At x U V k := fun k k1 k4 => ⟨hw k k1 k4, fun ⟨r, r0, h⟩ => (hn k k1 k4 r r0).1 h, fun ⟨r, r0, h⟩ => (hn k k1 k4 r r0).2.1 h,
    fun ⟨r, r0, h⟩ => (hn k k1 k4 r r0).2.2.1 h, fun ⟨r, r0, h⟩ => (hn k k1 k4 r r0).2.2.2 h⟩
  exact three (faces_of hU hV) h b1 b4 (A 0 (by decide) (by decide)) (A 2 (by decide) (by decide)) (A 3 (by decide) (by decide)) L

/-- `BipyramidWithAnUnbalancedVertexIsLocallyRupert` contains the theorems for three balanced vertices and for one balanced vertex. -/
theorem contains (H : BipyramidWithAnUnbalancedVertexIsLocallyRupert) : BipyramidWithThreeBalancedVerticesIsLocallyRupert ∧ BipyramidWithOneBalancedVertexIsLocallyRupert := by
  constructor
  · intro x U V hU hV y o h b1 b4 hw hn
    have F := faces_of hU hV
    have n1 : ¬ Balanced x 1 := fun B => not_lt.2 h B.2
    have n4 : ¬ Balanced x 4 := fun B => not_lt.2 ((wide_flip F).1 h) B.1
    have ne : ∀ k, Balanced x k → k ≠ 1 ∧ k ≠ 4 := fun k B => ⟨by rintro rfl; exact n1 B, by rintro rfl; exact n4 B⟩
    exact H x U V hU hV ⟨1, n1⟩ (fun k B => hw k (ne k B).1 (ne k B).2) fun k B => hn k (ne k B).1 (ne k B).2
  · intro x U V a0 a1 a2 a3 a4 c0 c1 c2 c3 c4 o h1 h4 hw hn
    have F : Faces x U V := ⟨a0, a1, a2, a3, a4, c0, c1, c2, c3, c4⟩
    have F2 := step_faces (step_faces F)
    have n1 : ¬ Balanced x 1 := fun B => not_lt.2 h1 B.1
    have n4 : ¬ Balanced x 4 := fun B => not_lt.2 h4 B.2
    have n3 : ¬ Balanced x 3 := fun B => not_lt.2 ((wide_flip F2).2 h1) B.2
    have n2 : ¬ Balanced x 2 := fun B => not_lt.2 ((wide_flip (step_faces F2)).1 h4) B.1
    have ne : ∀ k, Balanced x k → k = 0 := fun k B => by
      fin_cases k
      exacts [rfl, (n1 B).elim, (n2 B).elim, (n3 B).elim, (n4 B).elim]
    refine H x U V ?_ ?_ ⟨1, n1⟩ (fun k B => ?_) fun k B => ?_
    · intro i; fin_cases i
      exacts [rename a0 id (by decide), rename a1 id (by decide), rename a2 id (by decide), rename a3 id (by decide), rename a4 id (by decide)]
    · intro i; fin_cases i
      exacts [rename c0 id (by decide), rename c1 id (by decide), rename c2 id (by decide), rename c3 id (by decide), rename c4 id (by decide)]
    · obtain rfl := ne k B; exact hw
    · obtain rfl := ne k B; exact hn

/-! ### An example -/

local macro "face" d:ident : tactic => `(tactic| (intro j; fin_cases j <;> simp [$d:ident, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

/-- A bipyramid with a wide angle at `0`. The vertices `0`, `2` and `3` are balanced. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![!₂[0, -1, -3], !₂[1, 0, -2], !₂[1, 1, -1], !₂[-1, 3, 2], !₂[-2, 0, 3], !₂[0, 0, 3], !₂[0, 0, -3]]

/-- The outer normals of `ex` at the apex `5`. -/
noncomputable def exU : Fin 5 → ℝ³ := ![!₂[5, -6, 1], !₂[5, -1, 1], !₂[11, 5, 4], !₂[0, 2, 6], !₂[0, -12, 2]]

/-- The outer normals of `ex` at the apex `6`. -/
noncomputable def exV : Fin 5 → ℝ³ := ![!₂[1, 0, -1], !₂[1, 1, -1], !₂[1, 7, -4], !₂[-18, 4, -6], !₂[-6, 0, -2]]

theorem exU_normal : ∀ i : Fin 5, IsOuterNormal ex {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} (exU i) := by
  have h0 : IsOuterNormal ex {0, 1, 5} !₂[5, -6, 1] := PlaneThroughTwoEdges.outer_of 3 (by face ex)
  have h1 : IsOuterNormal ex {1, 2, 5} !₂[5, -1, 1] := PlaneThroughTwoEdges.outer_of 3 (by face ex)
  have h2 : IsOuterNormal ex {2, 3, 5} !₂[11, 5, 4] := PlaneThroughTwoEdges.outer_of 12 (by face ex)
  have h3 : IsOuterNormal ex {3, 4, 5} !₂[0, 2, 6] := PlaneThroughTwoEdges.outer_of 18 (by face ex)
  have h4 : IsOuterNormal ex {0, 4, 5} !₂[0, -12, 2] := PlaneThroughTwoEdges.outer_of 6 (by face ex)
  intro i; fin_cases i
  exacts [rename h0 id (by decide), rename h1 id (by decide), rename h2 id (by decide), rename h3 id (by decide), rename h4 id (by decide)]

theorem exV_normal : ∀ i : Fin 5, IsOuterNormal ex {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} (exV i) := by
  have h0 : IsOuterNormal ex {0, 1, 6} !₂[1, 0, -1] := PlaneThroughTwoEdges.outer_of 3 (by face ex)
  have h1 : IsOuterNormal ex {1, 2, 6} !₂[1, 1, -1] := PlaneThroughTwoEdges.outer_of 3 (by face ex)
  have h2 : IsOuterNormal ex {2, 3, 6} !₂[1, 7, -4] := PlaneThroughTwoEdges.outer_of 12 (by face ex)
  have h3 : IsOuterNormal ex {3, 4, 6} !₂[-18, 4, -6] := PlaneThroughTwoEdges.outer_of 18 (by face ex)
  have h4 : IsOuterNormal ex {0, 4, 6} !₂[-6, 0, -2] := PlaneThroughTwoEdges.outer_of 6 (by face ex)
  intro i; fin_cases i
  exacts [rename h0 id (by decide), rename h1 id (by decide), rename h2 id (by decide), rename h3 id (by decide), rename h4 id (by decide)]

theorem ex_isLocallyRupert (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (ex i)) := by
  refine bipyramidWithThreeBalancedVerticesIsLocallyRupert ex exU exV exU_normal exV_normal ?_ ?_ ?_ ?_ ?_ L
  · norm_num [ex, det3]
  · norm_num [ex, det3]
  · norm_num [ex, det3]
  · intro k k1 k4; fin_cases k <;> simp at k1 k4 <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · intro k k1 k4 r r0
    fin_cases k <;> simp at k1 k4 <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> linarith

/-- The hypotheses of `BipyramidWithAnUnbalancedVertexIsLocallyRupert` hold for `ex`. -/
theorem ex_isLocallyRupert' (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (ex i)) := by
  refine bipyramidWithAnUnbalancedVertexIsLocallyRupert ex exU exV exU_normal exV_normal ⟨1, ?_⟩ ?_ ?_ L
  · norm_num [ex, det3]
  · intro k B
    fin_cases k <;> simp [ex, det3] at B <;> norm_num at B <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · intro k B r r0
    fin_cases k <;> simp [ex, det3] at B <;> norm_num at B <;> simp [ex, exU, exV, PiLp.inner_apply, Fin.sum_univ_three] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> linarith

/-- The hypotheses of `BipyramidWithAnUnbalancedVertexIsLocallyRupert` hold for `OneBalancedVertex.ex`, where only the vertex `0` is balanced. -/
theorem ex_oneBalancedVertex (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (OneBalancedVertex.ex i)) := by
  have F := ex_faces
  have B0 : ∀ k : Fin 5, Balanced OneBalancedVertex.ex k → k = 0 := fun k B => by
    fin_cases k <;> simp [Balanced, O, OneBalancedVertex.ex, det3] at B ⊢ <;> norm_num at B
  refine bipyramidWithAnUnbalancedVertexIsLocallyRupert OneBalancedVertex.ex OneBalancedVertex.exU OneBalancedVertex.exV ?_ ?_ ⟨1, fun B => absurd (B0 1 B) (by decide)⟩ ?_ ?_ L
  · intro i; fin_cases i
    exacts [rename F.a0 id (by decide), rename F.a1 id (by decide), rename F.a2 id (by decide), rename F.a3 id (by decide), rename F.a4 id (by decide)]
  · intro i; fin_cases i
    exacts [rename F.b0 id (by decide), rename F.b1 id (by decide), rename F.b2 id (by decide), rename F.b3 id (by decide), rename F.b4 id (by decide)]
  · intro k B
    obtain rfl := B0 k B
    exact ex_wrong
  · intro k B
    obtain rfl := B0 k B
    exact ex_noView

end MinimalityExtra.ThreeBalancedVertices
