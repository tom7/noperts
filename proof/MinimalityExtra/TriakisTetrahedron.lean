module

public import MinimalityExtra
public import MinimalityExtra.TriangularShadow
public import MinimalityExtra.RigidAtView
public import MinimalityExtra.Counterforces
public import MinimalityExtra.MirrorView
import MinimalityExtra.PassageSymmetry
import Mathlib.Analysis.Matrix.Normed

/-!
# Triakis tetrahedra

The points `(1,1,1)`, `(1,-1,-1)`, `(-1,1,-1)`, `(-1,-1,1)` are the vertices of a regular tetrahedron, and the points `-a p` are the tops of
pyramids on its faces. For `-1 < a < 1/2` the shadow along `(1,1,1)` is a triangle, so the solid is locally Rupert (`isLocallyRupert_of_lt`).

For larger `a` a criterion for rigid views is needed. `rigidAt_of_forces`: Suppose that a force in the screen acts at some of the vertices,
that each of them is the only extreme vertex in the direction of its force, and that the forces are in balance (sum and torque are zero). If the
vertices do not lie in a line and not in a plane orthogonal to the view, then the view is rigid to first order.

For `1/√3 < a < 1` there is an inward motion at a view next to `(1,1,0)`, the normal of a mirror, so the solid is locally Rupert
(`isLocallyRupert_of_gt`). For `1/3 < a < 1/√3` the condition at the normal of a mirror holds (`rigidAlong`). So for `1/2 ≤ a < 1/√3` the solid is not
locally Rupert if the views `(x,y,z)` with `0 ≤ z ≤ y ≤ x` and `(1 - a)(x - y) ≤ 2 a z`, other than the normal, are rigid
(`not_isLocallyRupert_of_views`). This last condition is proved in `TriakisTetrahedronRigid.lean`, and nothing is decided at `a = 1/√3`.
-/

@[expose] public section

open Finset Filter Topology
open scoped RealInnerProductSpace Matrix

namespace TriakisTetrahedron

open MinimalityExtra

/-- The vertices of the tetrahedron, and the tops of the pyramids. -/
noncomputable def solid (a : ℝ) : Fin 8 → ℝ³ :=
  ![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1],
    !₂[-a, -a, -a], !₂[-a, a, a], !₂[a, -a, a], !₂[a, a, -a]]

theorem hasTriangularShadow {a : ℝ} (h0 : -1 < a) (h1 : a < 1 / 2) : HasTriangularShadow (univ.image (solid a)) := by
  have hm : ∀ i, solid a i ∈ univ.image (solid a) := fun i => mem_image_of_mem _ (mem_univ i)
  refine Minimality.TriangularShadow.hasTriangularShadow_of_weights (hm 1) (hm 2) (hm 3) (u := !₂[1, 1, 1]) ?_ ?_
  · simp [solid, Minimality.det3_expand]; norm_num
  · intro v hv v1 v2 v3
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    have key : ∀ t α β γ : ℝ, ∀ j, 0 < α → 0 < β → 0 < γ → α + β + γ = 1 →
        solid a j + t • !₂[1, 1, 1] = α • solid a 1 + β • solid a 2 + γ • solid a 3 →
        ∃ t α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
          solid a j + t • !₂[1, 1, 1] = α • solid a 1 + β • solid a 2 + γ • solid a 3 :=
      fun t α β γ _ h1 h2 h3 h4 h5 => ⟨t, α, β, γ, h1, h2, h3, h4, h5⟩
    fin_cases i
    · refine key (-4 / 3) (1 / 3) (1 / 3) (1 / 3) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      ext k; fin_cases k <;> simp [solid] <;> ring
    · exact absurd rfl v1
    · exact absurd rfl v2
    · exact absurd rfl v3
    · refine key (a - 1 / 3) (1 / 3) (1 / 3) (1 / 3) 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      ext k; fin_cases k <;> simp [solid] <;> ring
    · refine key (-(1 + a) / 3) ((1 - 2 * a) / 3) ((1 + a) / 3) ((1 + a) / 3) 5 (by linarith) (by linarith) (by linarith) (by ring) ?_
      ext k; fin_cases k <;> simp [solid] <;> ring
    · refine key (-(1 + a) / 3) ((1 + a) / 3) ((1 - 2 * a) / 3) ((1 + a) / 3) 6 (by linarith) (by linarith) (by linarith) (by ring) ?_
      ext k; fin_cases k <;> simp [solid] <;> ring
    · refine key (-(1 + a) / 3) ((1 + a) / 3) ((1 + a) / 3) ((1 - 2 * a) / 3) 7 (by linarith) (by linarith) (by linarith) (by ring) ?_
      ext k; fin_cases k <;> simp [solid] <;> ring

/-- With low pyramids the solid is locally Rupert. For `a ≤ 1/3` it is not a triakis tetrahedron any more, but the statement holds. -/
theorem isLocallyRupert_of_lt {a : ℝ} (h0 : -1 < a) (h1 : a < 1 / 2) : IsLocallyRupert (univ.image (solid a)) :=
  triangularShadowIsLocallyRupert _ (hasTriangularShadow h0 h1)

/-! ### Forces in balance -/

/-- If the points `x`, `y`, `z` keep their places on the screen, then the motion is zero. -/
theorem eq_zero_of_still {u ω τ x y z : ℝ³} (hx : ∀ n : ℝ³, ⟪n, u⟫ = 0 → ⟪n, cross ω x + τ⟫ = 0)
    (hy : ∀ n : ℝ³, ⟪n, u⟫ = 0 → ⟪n, cross ω y + τ⟫ = 0) (hz : ∀ n : ℝ³, ⟪n, u⟫ = 0 → ⟪n, cross ω z + τ⟫ = 0)
    (hxy : ⟪y - x, u⟫ ≠ 0) (hc : cross (y - x) (z - x) ≠ 0) : ω = 0 := by
  -- `ω × e` is parallel to `u`, so `(ω · u) e = (e · u) ω`
  have key : ∀ y : ℝ³, (∀ n : ℝ³, ⟪n, u⟫ = 0 → ⟪n, cross ω y + τ⟫ = 0) → ⟪ω, u⟫ • (y - x) = ⟪y - x, u⟫ • ω := by
    intro y hy
    have h : ∀ w : ℝ³, ⟪cross w u, cross ω (y - x)⟫ = 0 := by
      intro w
      have hw : ⟪cross w u, u⟫ = 0 := by simp only [Robust.inner3]; simp [cross]; ring
      have h1 := hy _ hw
      have h2 := hx _ hw
      have h3 : cross ω (y - x) = (cross ω y + τ) - (cross ω x + τ) := by
        ext k; fin_cases k <;> simp [cross] <;> ring
      rw [h3, inner_sub_right, h1, h2, sub_zero]
    have a0 := h !₂[1, 0, 0]
    have a1 := h !₂[0, 1, 0]
    have a2 := h !₂[0, 0, 1]
    simp only [Robust.inner3] at a0 a1 a2 ⊢
    simp [cross] at a0 a1 a2
    ext k
    fin_cases k <;> simp <;> linarith
  have ky := key y hy
  have kz := key z hz
  by_cases h0 : ⟪ω, u⟫ = 0
  · rw [h0, zero_smul] at ky
    exact (smul_eq_zero.1 ky.symm).resolve_left hxy
  · refine absurd ?_ hc
    have e1 : y - x = (⟪ω, u⟫⁻¹ * ⟪y - x, u⟫) • ω := by rw [mul_smul, ← ky, inv_smul_smul₀ h0]
    have e2 : z - x = (⟪ω, u⟫⁻¹ * ⟪z - x, u⟫) • ω := by rw [mul_smul, ← kz, inv_smul_smul₀ h0]
    rw [e1, e2]
    ext k; fin_cases k <;> simp [cross] <;> ring

/-- **Forces in balance make a view rigid.** The force `F i` acts at the vertex `v i` for `i ∈ I`. -/
theorem rigidAt_of_forces {ι : Type*} [Finite ι] {v : ι → ℝ³} {u : ℝ³} (I : Finset ι) (F : ι → ℝ³) (hF : ∀ i ∈ I, ⟪F i, u⟫ = 0)
    (hs : ∀ i ∈ I, ∀ j, j ≠ i → ⟪F i, v j⟫ < ⟪F i, v i⟫) (h0 : ∑ i ∈ I, F i = 0) (h1 : ∑ i ∈ I, cross (v i) (F i) = 0)
    (hI : ∃ i ∈ I, ∃ j ∈ I, ∃ k ∈ I, ⟪v j - v i, u⟫ ≠ 0 ∧ cross (v j - v i) (v k - v i) ≠ 0) : Robust.RigidAt v u := by
  intro ω τ hω
  by_contra hcon
  push Not at hcon
  -- near the direction of the force, only `v i` is extreme, so it does not move outward
  have near : ∀ i ∈ I, ∀ n : ℝ³, ⟪n, u⟫ = 0 → ∀ᶠ ε : ℝ in nhds 0, ⟪F i + ε • n, cross ω (v i) + τ⟫ ≤ 0 := by
    intro i hi n hn
    have ev : ∀ᶠ ε : ℝ in nhds 0, ∀ j, j ≠ i → ⟪F i + ε • n, v j⟫ < ⟪F i + ε • n, v i⟫ := by
      rw [Filter.eventually_all]
      intro j
      by_cases hj : j = i
      · exact Filter.Eventually.of_forall fun _ h => absurd hj h
      · have c : ∀ x : ℝ³, Filter.Tendsto (fun ε : ℝ => ⟪F i + ε • n, x⟫) (nhds 0) (nhds ⟪F i, x⟫) := by
          intro x
          have h : Continuous fun ε : ℝ => ⟪F i + ε • n, x⟫ := by fun_prop
          simpa using h.tendsto 0
        exact ((c _).eventually_lt (c _) (hs i hi j hj)).mono fun _ h _ => h
    filter_upwards [ev] with ε hε
    obtain ⟨k, hk, hk'⟩ := hcon (F i + ε • n) (by rw [inner_add_left, real_inner_smul_left, hF i hi, hn]; ring)
    have : k = i := by
      by_contra hki
      exact absurd (hk i) (not_le.2 (hε k hki))
    exact this ▸ hk'
  have le : ∀ i ∈ I, ⟪F i, cross ω (v i) + τ⟫ ≤ 0 := fun i hi => by simpa using (near i hi 0 (by simp)).self_of_nhds
  have sum : ∑ i ∈ I, ⟪F i, cross ω (v i) + τ⟫ = 0 := by
    have e : ∀ i, ⟪F i, cross ω (v i) + τ⟫ = ⟪ω, cross (v i) (F i)⟫ + ⟪F i, τ⟫ := by
      intro i; simp only [Robust.inner3]; simp [cross]; ring
    simp only [e]
    rw [sum_add_distrib, ← inner_sum, ← sum_inner, h0, h1]; simp
  have eq := (sum_eq_zero_iff_of_nonpos le).1 sum
  have still : ∀ i ∈ I, ∀ n : ℝ³, ⟪n, u⟫ = 0 → ⟪n, cross ω (v i) + τ⟫ = 0 := by
    intro i hi
    have half : ∀ n : ℝ³, ⟪n, u⟫ = 0 → ⟪n, cross ω (v i) + τ⟫ ≤ 0 := by
      intro n hn
      obtain ⟨ε, h, hε⟩ := (((near i hi n hn).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε ∈ Set.Ioi 0)).exists
      rw [inner_add_left, eq i hi, zero_add, real_inner_smul_left] at h
      exact nonpos_of_mul_nonpos_right h hε
    intro n hn
    have h := half (-n) (by rw [inner_neg_left, hn, neg_zero])
    rw [inner_neg_left] at h
    exact le_antisymm (half n hn) (by linarith)
  obtain ⟨i, hi, j, hj, k, hk, g1, g2⟩ := hI
  exact hω (eq_zero_of_still (still i hi) (still j hj) (still k hk) g1 g2)

/-! ### Views near a coordinate axis -/

/-- The force `(D (u × v)) × u` for `D = diag (-2a, 2a, 1-a)` at the vertex `v`. -/
noncomputable def force (a x y z : ℝ) (v : ℝ³) : ℝ³ :=
  cross !₂[-(2 * a) * (y * v 2 - z * v 1), 2 * a * (z * v 0 - x * v 2), (1 - a) * (x * v 1 - y * v 0)] !₂[x, y, z]

/-- Each vertex of the tetrahedron is the only extreme one in the direction of its force. Here the view is `(z + s + t, z + s, z)`. -/
theorem force_lt {k z s t : ℝ} (hk : 0 ≤ k) (hk' : 0 < 1 - k) (hz : 0 ≤ z) (hs : 0 ≤ s) (ht' : 0 < t) (h : 0 < (1 - k) * t - 2 * (1 + k) * z) :
    ∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 8)), ∀ j, j ≠ i →
      ⟪force ((1 + k) / 2) (z + s + t) (z + s) z (solid ((1 + k) / 2) i), solid ((1 + k) / 2) j⟫ <
        ⟪force ((1 + k) / 2) (z + s + t) (z + s) z (solid ((1 + k) / 2) i), solid ((1 + k) / 2) i⟫ := by
  obtain ⟨g, hg⟩ : ∃ g, g = (1 - k) * t - 2 * (1 + k) * z := ⟨_, rfl⟩
  have hg' : 0 < g := by rw [hg]; exact h
  -- all products of degree two of the lengths, and their products with the Bernstein polynomials in `k`
  have p0 := mul_pos ht' ht'
  have p1 := mul_nonneg ht'.le hs
  have p2 := mul_nonneg ht'.le hz
  have p3 := mul_nonneg hs hz
  have p4 := mul_nonneg hs hs
  have p5 := mul_nonneg hz hz
  have p6 := mul_pos ht' hg'
  have p7 := mul_nonneg hs hg'.le
  have p8 := mul_nonneg hz hg'.le
  have b0 : 0 ≤ k ^ 0 * (1 - k) ^ 3 := mul_nonneg (pow_nonneg hk _) (pow_nonneg hk'.le _)
  have q00 := mul_nonneg b0 p0.le
  have q10 := mul_nonneg b0 p1
  have q20 := mul_nonneg b0 p2
  have q30 := mul_nonneg b0 p3
  have q40 := mul_nonneg b0 p4
  have q50 := mul_nonneg b0 p5
  have q60 := mul_nonneg b0 p6.le
  have q70 := mul_nonneg b0 p7
  have q80 := mul_nonneg b0 p8
  have b1 : 0 ≤ k ^ 1 * (1 - k) ^ 2 := mul_nonneg (pow_nonneg hk _) (pow_nonneg hk'.le _)
  have q01 := mul_nonneg b1 p0.le
  have q11 := mul_nonneg b1 p1
  have q21 := mul_nonneg b1 p2
  have q31 := mul_nonneg b1 p3
  have q41 := mul_nonneg b1 p4
  have q51 := mul_nonneg b1 p5
  have q61 := mul_nonneg b1 p6.le
  have q71 := mul_nonneg b1 p7
  have q81 := mul_nonneg b1 p8
  have b2 : 0 ≤ k ^ 2 * (1 - k) ^ 1 := mul_nonneg (pow_nonneg hk _) (pow_nonneg hk'.le _)
  have q02 := mul_nonneg b2 p0.le
  have q12 := mul_nonneg b2 p1
  have q22 := mul_nonneg b2 p2
  have q32 := mul_nonneg b2 p3
  have q42 := mul_nonneg b2 p4
  have q52 := mul_nonneg b2 p5
  have q62 := mul_nonneg b2 p6.le
  have q72 := mul_nonneg b2 p7
  have q82 := mul_nonneg b2 p8
  have b3 : 0 ≤ k ^ 3 * (1 - k) ^ 0 := mul_nonneg (pow_nonneg hk _) (pow_nonneg hk'.le _)
  have q03 := mul_nonneg b3 p0.le
  have q13 := mul_nonneg b3 p1
  have q23 := mul_nonneg b3 p2
  have q33 := mul_nonneg b3 p3
  have q43 := mul_nonneg b3 p4
  have q53 := mul_nonneg b3 p5
  have q63 := mul_nonneg b3 p6.le
  have q73 := mul_nonneg b3 p7
  have q83 := mul_nonneg b3 p8
  intro i hi j hj
  simp only [mem_insert, mem_singleton] at hi
  rw [← sub_pos]
  subst hg
  rcases hi with rfl | rfl | rfl | rfl <;> fin_cases j <;> first
    | exact absurd rfl hj
    | (simp only [Robust.inner3]
       simp [force, cross, solid]
       linarith only [p0, p1, p2, p3, p4, p5, p6, p7, p8, q00, q10, q20, q30, q40, q50, q60, q70, q80, q01, q11, q21, q31, q41, q51, q61, q71, q81, q02, q12, q22, q32, q42, q52, q62, q72, q82, q03, q13, q23, q33, q43, q53, q63, q73, q83])

/-- At the views `(x, y, z)` with `0 ≤ z ≤ y ≤ x` and `2 a z < (1 - a) (x - y)` the forces at the four vertices of the tetrahedron are in balance. -/
theorem rigidAt_axis {a x y z : ℝ} (ha : 1 / 2 ≤ a) (ha' : a < 1) (hz : 0 ≤ z) (hy : z ≤ y) (h : 2 * a * z < (1 - a) * (x - y)) :
    Robust.RigidAt (solid a) !₂[x, y, z] := by
  have hb : 0 < 1 - a := by linarith
  have ht : 0 < x - y := by
    by_contra hc
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a) hz, mul_nonneg hb.le (by linarith : 0 ≤ y - x)]
  obtain ⟨t, rfl⟩ : ∃ t, x = y + t := ⟨x - y, by ring⟩
  obtain ⟨s, rfl⟩ : ∃ s, y = z + s := ⟨y - z, by ring⟩
  obtain ⟨k, rfl⟩ : ∃ k, a = (1 + k) / 2 := ⟨2 * a - 1, by ring⟩
  have hs : 0 ≤ s := by linarith
  have hk : 0 ≤ k := by linarith
  have hk' : 0 < 1 - k := by linarith
  have ht' : 0 < t := by linarith
  refine rigidAt_of_forces {0, 1, 2, 3} (fun i => force ((1 + k) / 2) (z + s + t) (z + s) z (solid ((1 + k) / 2) i)) ?_ ?_ ?_ ?_ ?_
  · intro i _
    simp only [Robust.inner3]; simp [force, cross]; ring
  · exact force_lt hk hk' hz hs ht' (by linarith)
  · ext i; fin_cases i <;> simp [force, cross, solid] <;> ring
  · ext i; fin_cases i <;> simp [force, cross, solid] <;> ring
  · refine ⟨1, by simp, 2, by simp, 3, by simp, ?_, fun h => ?_⟩
    · simp only [Robust.inner3]; simp [solid]; intro h; linarith
    · have := congrFun (congrArg (fun v : ℝ³ => v.ofLp) h) 0
      norm_num [cross, solid] at this

/-! ### High pyramids: a motion next to the normal of a mirror

The direction `(1, 1, 0)` is the normal of a mirror. Turn the view a little, so that the outline is the pentagon with the corners `6, 1, 2, 5, 0`. The
points `1`, `2`, `5`, `6` lie in the mirror plane through the center, and `0` lies in front of it. The motion turns the solid so that `0` moves
inward, and with a small spin the four others move like a stretch of the plane, which makes the shadow narrower and higher. -/

/-- The view `(1 + ε, 1 - ε, -k ε)`. -/
noncomputable def tiltView (k ε : ℝ) : ℝ³ := !₂[1 + ε, 1 - ε, -(k * ε)]

/-- The infinitesimal rotation at the view `tiltView k ε`. -/
noncomputable def tiltRot (k ε : ℝ) : ℝ³ := !₂[k * ε - k, k + k * ε, 2]

/-- From vertex `i` to vertex `j` there is a side of the shadow, and both ends move to its inner side. -/
def Edge (a k f : ℝ) (i j : Fin 8) (ε : ℝ) : Prop :=
  (∀ v, v ≠ i → v ≠ j → 0 < det3 (solid a j - solid a i) (solid a v - solid a i) (tiltView k ε)) ∧
    0 < det3 (solid a j - solid a i) (cross (tiltRot k ε) (solid a i) + !₂[0, 0, ε * f]) (tiltView k ε) ∧
    0 < det3 (solid a j - solid a i) (cross (tiltRot k ε) (solid a j) + !₂[0, 0, ε * f]) (tiltView k ε)

/-- The sign of a polynomial next to zero. -/
theorem ev_pos {g : ℝ → ℝ} {c₀ c₁ c₂ c₃ : ℝ} (hg : ∀ ε, g ε = c₀ + c₁ * ε + c₂ * ε ^ 2 + c₃ * ε ^ 3) (h : 0 < c₀ ∨ c₀ = 0 ∧ 0 < c₁) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g ε := by
  rcases h with h | ⟨h0, h1⟩
  · have c : Continuous fun ε : ℝ => c₀ + c₁ * ε + c₂ * ε ^ 2 + c₃ * ε ^ 3 := by fun_prop
    have l := (c.tendsto 0).eventually (lt_mem_nhds (a := 0) (by simpa using h))
    exact (l.filter_mono nhdsWithin_le_nhds).mono fun ε h => by rw [hg]; exact h
  · have c : Continuous fun ε : ℝ => c₁ + c₂ * ε + c₃ * ε ^ 2 := by fun_prop
    have l := (c.tendsto 0).eventually (lt_mem_nhds (a := 0) (by simpa using h1))
    filter_upwards [l.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε h2 h3
    have := mul_pos (Set.mem_Ioi.1 h3) h2
    rw [hg, h0]; linarith

theorem edge61 {a k f : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) (h2 : k ^ 2 < f) (h3 : a * k ^ 2 + f < 2 * (1 - a)) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Edge a k f 6 1 ε := by
  refine (eventually_all.2 fun v => ?_).and (Eventually.and ?_ ?_)
  · fin_cases v
    · refine (ev_pos (c₀ := (-2) + (6) * a ^ 1) (c₁ := (2) + (-2) * k ^ 1 + (2) * a ^ 1 + (2) * a ^ 1 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · exact Eventually.of_forall fun _ _ h => absurd rfl h
    · refine (ev_pos (c₀ := (4) + (4) * a ^ 1) (c₁ := 0) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · refine (ev_pos (c₀ := (-2) + (6) * a ^ 1) (c₁ := (-2) + (2) * k ^ 1 + (-2) * a ^ 1 + (-2) * a ^ 1 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · refine (ev_pos (c₀ := (6) * a ^ 1 + (-2) * a ^ 2) (c₁ := (-2) * a ^ 1 + (2) * a ^ 1 * k ^ 1 + (-2) * a ^ 2 + (-2) * a ^ 2 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · refine (ev_pos (c₀ := (4) * a ^ 1 + (4) * a ^ 2) (c₁ := 0) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · exact Eventually.of_forall fun _ h _ => absurd rfl h
    · refine (ev_pos (c₀ := (6) * a ^ 1 + (-2) * a ^ 2) (c₁ := (2) * a ^ 1 + (-2) * a ^ 1 * k ^ 1 + (2) * a ^ 2 + (2) * a ^ 2 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
  · refine (ev_pos (c₀ := 0) (c₁ := (-2) * f ^ 1 + (4) * a ^ 1 + (2) * a ^ 1 * f ^ 1 + (-2) * a ^ 1 * k ^ 2 + (4) * a ^ 2 + (2) * a ^ 2 * k ^ 2) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h => h
    · simp [det3, cross, solid, tiltView, tiltRot]; ring
    · exact Or.inr ⟨rfl, by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1), mul_pos (sub_pos.2 ha) (sub_pos.2 h3), mul_pos (sub_pos.2 ha1) (sub_pos.2 h3), sq_nonneg k]⟩
  · refine (ev_pos (c₀ := 0) (c₁ := (4) + (-2) * f ^ 1 + (2) * k ^ 2 + (4) * a ^ 1 + (2) * a ^ 1 * f ^ 1 + (-2) * a ^ 1 * k ^ 2) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h => h
    · simp [det3, cross, solid, tiltView, tiltRot]; ring
    · exact Or.inr ⟨rfl, by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1), mul_pos (sub_pos.2 ha) (sub_pos.2 h3), mul_pos (sub_pos.2 ha1) (sub_pos.2 h3), sq_nonneg k]⟩

theorem edge12 {a k f : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) (h2 : k ^ 2 < f) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Edge a k f 1 2 ε := by
  refine (eventually_all.2 fun v => ?_).and (Eventually.and ?_ ?_)
  · fin_cases v
    · refine (ev_pos (c₀ := (8)) (c₁ := (4) * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · exact Eventually.of_forall fun _ h _ => absurd rfl h
    · exact Eventually.of_forall fun _ _ h => absurd rfl h
    · refine (ev_pos (c₀ := (8)) (c₁ := (-4) * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · refine (ev_pos (c₀ := (4) + (-4) * a ^ 1) (c₁ := (-4) * a ^ 1 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · refine (ev_pos (c₀ := (4) + (4) * a ^ 1) (c₁ := 0) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · refine (ev_pos (c₀ := (4) + (4) * a ^ 1) (c₁ := 0) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · refine (ev_pos (c₀ := (4) + (-4) * a ^ 1) (c₁ := (4) * a ^ 1 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
  · refine (ev_pos (c₀ := 0) (c₁ := (4) * f ^ 1 + (-4) * k ^ 2) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h => h
    · simp [det3, cross, solid, tiltView, tiltRot]; ring
    · exact Or.inr ⟨rfl, by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1), sq_nonneg k]⟩
  · refine (ev_pos (c₀ := 0) (c₁ := (4) * f ^ 1 + (-4) * k ^ 2) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h => h
    · simp [det3, cross, solid, tiltView, tiltRot]; ring
    · exact Or.inr ⟨rfl, by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1), sq_nonneg k]⟩

theorem edge25 {a k f : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) (h2 : k ^ 2 < f) (h3 : a * k ^ 2 + f < 2 * (1 - a)) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Edge a k f 2 5 ε := by
  refine (eventually_all.2 fun v => ?_).and (Eventually.and ?_ ?_)
  · fin_cases v
    · refine (ev_pos (c₀ := (-2) + (6) * a ^ 1) (c₁ := (-2) + (-2) * k ^ 1 + (-2) * a ^ 1 + (2) * a ^ 1 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · refine (ev_pos (c₀ := (4) + (4) * a ^ 1) (c₁ := 0) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · exact Eventually.of_forall fun _ h _ => absurd rfl h
    · refine (ev_pos (c₀ := (-2) + (6) * a ^ 1) (c₁ := (2) + (2) * k ^ 1 + (2) * a ^ 1 + (-2) * a ^ 1 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · refine (ev_pos (c₀ := (6) * a ^ 1 + (-2) * a ^ 2) (c₁ := (2) * a ^ 1 + (2) * a ^ 1 * k ^ 1 + (2) * a ^ 2 + (-2) * a ^ 2 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · exact Eventually.of_forall fun _ _ h => absurd rfl h
    · refine (ev_pos (c₀ := (4) * a ^ 1 + (4) * a ^ 2) (c₁ := 0) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · refine (ev_pos (c₀ := (6) * a ^ 1 + (-2) * a ^ 2) (c₁ := (-2) * a ^ 1 + (-2) * a ^ 1 * k ^ 1 + (-2) * a ^ 2 + (2) * a ^ 2 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
  · refine (ev_pos (c₀ := 0) (c₁ := (4) + (-2) * f ^ 1 + (2) * k ^ 2 + (4) * a ^ 1 + (2) * a ^ 1 * f ^ 1 + (-2) * a ^ 1 * k ^ 2) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h => h
    · simp [det3, cross, solid, tiltView, tiltRot]; ring
    · exact Or.inr ⟨rfl, by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1), mul_pos (sub_pos.2 ha) (sub_pos.2 h3), mul_pos (sub_pos.2 ha1) (sub_pos.2 h3), sq_nonneg k]⟩
  · refine (ev_pos (c₀ := 0) (c₁ := (-2) * f ^ 1 + (4) * a ^ 1 + (2) * a ^ 1 * f ^ 1 + (-2) * a ^ 1 * k ^ 2 + (4) * a ^ 2 + (2) * a ^ 2 * k ^ 2) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h => h
    · simp [det3, cross, solid, tiltView, tiltRot]; ring
    · exact Or.inr ⟨rfl, by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1), mul_pos (sub_pos.2 ha) (sub_pos.2 h3), mul_pos (sub_pos.2 ha1) (sub_pos.2 h3), sq_nonneg k]⟩

theorem edge50 {a k f : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) (h1 : 1 - a < a * k) (h3 : a * k ^ 2 + f < 2 * (1 - a)) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Edge a k f 5 0 ε := by
  refine (eventually_all.2 fun v => ?_).and (Eventually.and ?_ ?_)
  · fin_cases v
    · exact Eventually.of_forall fun _ _ h => absurd rfl h
    · refine (ev_pos (c₀ := (2) + (2) * a ^ 1) (c₁ := (-2) + (2) * k ^ 1 + (-2) * a ^ 1 + (2) * a ^ 1 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · refine (ev_pos (c₀ := (-2) + (6) * a ^ 1) (c₁ := (-2) + (-2) * k ^ 1 + (-2) * a ^ 1 + (2) * a ^ 1 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · refine (ev_pos (c₀ := 0) (c₁ := (4) + (-4) * a ^ 1 + (4) * a ^ 1 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inr ⟨rfl, by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1), mul_pos (sub_pos.2 ha) (sub_pos.2 h3), mul_pos (sub_pos.2 ha1) (sub_pos.2 h3), sq_nonneg k]⟩
    · refine (ev_pos (c₀ := (2) * a ^ 1 + (2) * a ^ 2) (c₁ := (-2) * a ^ 1 + (2) * a ^ 1 * k ^ 1 + (-2) * a ^ 2 + (2) * a ^ 2 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · exact Eventually.of_forall fun _ h _ => absurd rfl h
    · refine (ev_pos (c₀ := (4) * a ^ 1 + (-4) * a ^ 2) (c₁ := (4) * a ^ 1 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · refine (ev_pos (c₀ := (2) * a ^ 1 + (2) * a ^ 2) (c₁ := (-6) * a ^ 1 + (2) * a ^ 1 * k ^ 1 + (2) * a ^ 2 + (-2) * a ^ 2 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
  · refine (ev_pos (c₀ := 0) (c₁ := (4) * a ^ 1 + (-2) * a ^ 1 * f ^ 1 + (-4) * a ^ 2 + (-2) * a ^ 2 * k ^ 2) (c₂ := (2) * f ^ 1 + (4) * a ^ 1 * k ^ 1 + (2) * a ^ 1 * k ^ 2) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h => h
    · simp [det3, cross, solid, tiltView, tiltRot]; ring
    · exact Or.inr ⟨rfl, by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1), mul_pos (sub_pos.2 ha) (sub_pos.2 h3), mul_pos (sub_pos.2 ha1) (sub_pos.2 h3), sq_nonneg k]⟩
  · refine (ev_pos (c₀ := (-4) + (4) * a ^ 1 + (4) * a ^ 1 * k ^ 1) (c₁ := (-8) * k ^ 1 + (-2) * a ^ 1 * f ^ 1 + (-2) * a ^ 1 * k ^ 2) (c₂ := (2) * f ^ 1 + (2) * k ^ 2) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h => h
    · simp [det3, cross, solid, tiltView, tiltRot]; ring
    · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])

theorem edge06 {a k f : ℝ} (ha : 1 / 2 < a) (ha1 : a < 1) (h1 : 1 - a < a * k) (h3 : a * k ^ 2 + f < 2 * (1 - a)) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Edge a k f 0 6 ε := by
  refine (eventually_all.2 fun v => ?_).and (Eventually.and ?_ ?_)
  · fin_cases v
    · exact Eventually.of_forall fun _ h _ => absurd rfl h
    · refine (ev_pos (c₀ := (-2) + (6) * a ^ 1) (c₁ := (2) + (-2) * k ^ 1 + (2) * a ^ 1 + (2) * a ^ 1 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · refine (ev_pos (c₀ := (2) + (2) * a ^ 1) (c₁ := (2) + (2) * k ^ 1 + (2) * a ^ 1 + (2) * a ^ 1 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · refine (ev_pos (c₀ := 0) (c₁ := (-4) + (4) * a ^ 1 + (4) * a ^ 1 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inr ⟨rfl, by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1), mul_pos (sub_pos.2 ha) (sub_pos.2 h3), mul_pos (sub_pos.2 ha1) (sub_pos.2 h3), sq_nonneg k]⟩
    · refine (ev_pos (c₀ := (2) * a ^ 1 + (2) * a ^ 2) (c₁ := (2) * a ^ 1 + (2) * a ^ 1 * k ^ 1 + (2) * a ^ 2 + (2) * a ^ 2 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · refine (ev_pos (c₀ := (4) * a ^ 1 + (-4) * a ^ 2) (c₁ := (4) * a ^ 1 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
    · exact Eventually.of_forall fun _ _ h => absurd rfl h
    · refine (ev_pos (c₀ := (2) * a ^ 1 + (2) * a ^ 2) (c₁ := (6) * a ^ 1 + (2) * a ^ 1 * k ^ 1 + (-2) * a ^ 2 + (-2) * a ^ 2 * k ^ 1) (c₂ := 0) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h _ _ => h
      · simp [det3, solid, tiltView]; ring
      · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
  · refine (ev_pos (c₀ := (4) + (-4) * a ^ 1 + (4) * a ^ 1 * k ^ 1) (c₁ := (8) * k ^ 1 + (-2) * a ^ 1 * f ^ 1 + (-2) * a ^ 1 * k ^ 2) (c₂ := (-2) * f ^ 1 + (-2) * k ^ 2) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h => h
    · simp [det3, cross, solid, tiltView, tiltRot]; ring
    · exact Or.inl (by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1)])
  · refine (ev_pos (c₀ := 0) (c₁ := (4) * a ^ 1 + (-2) * a ^ 1 * f ^ 1 + (-4) * a ^ 2 + (-2) * a ^ 2 * k ^ 2) (c₂ := (-2) * f ^ 1 + (4) * a ^ 1 * k ^ 1 + (-2) * a ^ 1 * k ^ 2) (c₃ := 0) (fun ε => ?_) ?_).mono fun _ h => h
    · simp [det3, cross, solid, tiltView, tiltRot]; ring
    · exact Or.inr ⟨rfl, by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 ha1), mul_pos (sub_pos.2 ha) (sub_pos.2 h3), mul_pos (sub_pos.2 ha1) (sub_pos.2 h3), sq_nonneg k]⟩
/-- With high pyramids the solid is locally Rupert. -/
theorem isLocallyRupert_of_gt {a : ℝ} (h0 : 0 < a) (h : 1 < 3 * a ^ 2) (h1 : a < 1) : IsLocallyRupert (univ.image (solid a)) := by
  have ha : 1 / 2 < a := by nlinarith
  -- the direction `k` of the tilt and the translation `f`
  obtain ⟨k, k1, k2⟩ : ∃ k, 1 - a < a * k ∧ (1 + a) * k ^ 2 < 2 * (1 - a) := by
    have c : Continuous fun k : ℝ => (1 + a) * k ^ 2 := by fun_prop
    have h2 : (1 + a) * ((1 - a) / a) ^ 2 < 2 * (1 - a) := by
      rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h)]
    have l := ((c.tendsto _).eventually (gt_mem_nhds h2)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi ((1 - a) / a)))
    obtain ⟨k, k2, k1⟩ := (l.and self_mem_nhdsWithin).exists
    refine ⟨k, ?_, k2⟩
    have := (div_lt_iff₀ h0).1 (Set.mem_Ioi.1 k1)
    linarith
  obtain ⟨f, f1, f2⟩ := exists_between (show k ^ 2 < 2 * (1 - a) - a * k ^ 2 by linarith)
  have h3 : a * k ^ 2 + f < 2 * (1 - a) := by linarith
  obtain ⟨ε, e1, e2, e3, e4, e5⟩ := ((edge61 ha h1 f1 h3).and ((edge12 ha h1 f1).and ((edge25 ha h1 f1 h3).and
    ((edge50 ha h1 k1 h3).and (edge06 ha h1 k1 h3))))).exists
  let r : ZMod 5 → Fin 8 := ![6, 1, 2, 5, 0]
  have E : ∀ m, Edge a k f (r m) (r (m + 1)) ε := by
    intro m
    fin_cases m
    exacts [e1, e2, e3, e4, e5]
  refine (motionWithoutCounterforcesIsFree _ 5 (fun m => solid a (r m)) (tiltView k ε) (tiltRot k ε) !₂[0, 0, ε * f]
    (fun m => mem_image_of_mem _ (mem_univ _)) ?_ (fun m => ⟨(E m).2.1.le, (E m).2.2.le⟩) ?_).2
  · intro m v hv n1 n2
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    exact (E m).1 i (fun h => n1 (by rw [h])) fun h => n2 (by rw [h])
  · intro c d _ hc hd _ _ m
    exact ⟨by_contra fun h => (E m).2.1.ne' (hc m h), by_contra fun h => (E m).2.2.ne' (hd m h)⟩

/-! ### The normal of a mirror -/

open Robust

/-- The solid in coordinates in which the mirror is `x₂ ↦ -x₂`. -/
noncomputable def turned (a : ℝ) : Fin 8 → ℝ³ :=
  ![!₂[0, 1, √2], !₂[-√2, -1, 0], !₂[√2, -1, 0], !₂[0, 1, -√2],
    !₂[0, -a, -(a * √2)], !₂[a * √2, a, 0], !₂[-(a * √2), a, 0], !₂[0, -a, a * √2]]

/-- If a corner is the only extreme point in the direction `m` and does not move in the direction `m`, then it stands still. -/
theorem still_of_row {v : Fin 8 → ℝ³} {A B C D E F : ℝ} (H : ∀ m0 m1 : ℝ, ∃ i, (∀ j, m0 * v j 0 + m1 * v j 1 ≤ m0 * v i 0 + m1 * v i 1) ∧
      (v i 2 = 0 → m0 * (E + A * v i 0 + B * v i 1) + m1 * (F + C * v i 0 + D * v i 1) ≤ 0) ∧
      (v i 2 ≠ 0 → 0 ≤ A * m0 ^ 2 + (B + C) * m0 * m1 + D * m1 ^ 2)) {i : Fin 8} (hi : v i 2 = 0) {m0 m1 : ℝ}
    (hm : ∀ j, j ≠ i → m0 * v j 0 + m1 * v j 1 < m0 * v i 0 + m1 * v i 1)
    (h0 : m0 * (E + A * v i 0 + B * v i 1) + m1 * (F + C * v i 0 + D * v i 1) = 0) :
    E + A * v i 0 + B * v i 1 = 0 ∧ F + C * v i 0 + D * v i 1 = 0 := by
  have near : ∀ n0 n1 : ℝ, n0 * (E + A * v i 0 + B * v i 1) + n1 * (F + C * v i 0 + D * v i 1) ≤ 0 := by
    intro n0 n1
    have ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ j, j ≠ i → (m0 + ε * n0) * v j 0 + (m1 + ε * n1) * v j 1 < (m0 + ε * n0) * v i 0 + (m1 + ε * n1) * v i 1 := by
      rw [eventually_all]
      intro j
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ h => absurd hj h
      have c : ∀ j, Tendsto (fun ε : ℝ => (m0 + ε * n0) * v j 0 + (m1 + ε * n1) * v j 1) (𝓝 0) (𝓝 (m0 * v j 0 + m1 * v j 1)) := by
        intro j
        have h : Continuous fun ε : ℝ => (m0 + ε * n0) * v j 0 + (m1 + ε * n1) * v j 1 := by fun_prop
        simpa using h.tendsto 0
      exact ((c j).eventually_lt (c i) (hm j hj)).mono fun _ h _ => h
    obtain ⟨ε, h, hε⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioi 0)).exists
    obtain ⟨k, k1, k2, -⟩ := H (m0 + ε * n0) (m1 + ε * n1)
    have : k = i := by
      by_contra hk
      exact absurd (k1 i) (not_le.2 (h k hk))
    subst this
    refine nonpos_of_mul_nonpos_right (a := ε) ?_ hε
    linarith [k2 hi]
  have a1 := near 1 0
  have a2 := near (-1) 0
  have a3 := near 0 1
  have a4 := near 0 (-1)
  constructor <;> linarith

theorem rigidAlong {a : ℝ} (h0 : 1 / 3 < a) (h : 3 * a ^ 2 < 1) : MirrorView.RigidAlong (turned a) := by
  have h1 : a < 1 := by nlinarith
  have w2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w, w = √2 := ⟨_, rfl⟩
  rw [← hw] at w2
  -- the forces
  obtain ⟨r, hr⟩ : ∃ r, r = (1 - a) / (2 * a) := ⟨_, rfl⟩
  have r0 : 2 * a * r = 1 - a := by rw [hr]; field_simp
  have rp : 0 < r := by rw [hr]; exact div_pos (by linarith) (by linarith)
  have r1 : r < 1 := by nlinarith
  have q1 : a * r < (1 + a) * r ^ 2 := by nlinarith
  have q2 : 2 * (1 - a) * r < 1 + a := by nlinarith
  obtain ⟨e, e1, e2⟩ : ∃ e, r < e ∧ a * e < (1 + a) * r ^ 2 ∧ 2 * (1 - a) * e < 1 + a := by
    have c1 : Continuous fun e : ℝ => a * e := by fun_prop
    have c2 : Continuous fun e : ℝ => 2 * (1 - a) * e := by fun_prop
    have l := ((c1.tendsto r).eventually (gt_mem_nhds q1)).and ((c2.tendsto r).eventually (gt_mem_nhds q2))
    obtain ⟨e, h, he⟩ := ((l.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ e in 𝓝[>] r, e ∈ Set.Ioi r)).exists
    exact ⟨e, he, h⟩
  obtain ⟨μ, m0, m1, m2⟩ : ∃ μ, 0 < μ ∧ μ < r ∧ a * e < (1 + a) * μ ^ 2 := by
    have c1 : Continuous fun e : ℝ => (1 + a) * e ^ 2 := by fun_prop
    have l := ((c1.tendsto r).eventually (lt_mem_nhds e2.1)).and (lt_mem_nhds rp)
    obtain ⟨μ, h, he⟩ := ((l.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ e in 𝓝[<] r, e ∈ Set.Iio r)).exists
    exact ⟨μ, h.2, he, h.1⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (1 + a) * μ ^ 2 - a * e := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; linarith
  have x1 : 1 - a < 2 * a * e := by rw [← r0]; exact mul_lt_mul_of_pos_left e1 (by linarith)
  have x2 : 2 * a * μ < 1 - a := by rw [← r0]; exact mul_lt_mul_of_pos_left m1 (by linarith)
  have x3 : 0 < a * g := mul_pos (by linarith) g0
  have x4 : 0 < a * μ := mul_pos (by linarith) m0
  have x5 : 0 < e := rp.trans e1
  have x6 : a * g < g := by nlinarith
  have y1 : w * g * w = 2 * g := by linear_combination g * w2
  have y2 : w * g * (a * w) = 2 * (a * g) := by linear_combination a * g * w2
  have y3 : w * e * w = 2 * e := by linear_combination e * w2
  have y4 : w * e * (a * w) = 2 * (a * e) := by linear_combination a * e * w2
  have y5 : w * μ * w = 2 * μ := by linear_combination μ * w2
  have y6 : w * μ * (a * w) = 2 * (a * μ) := by linear_combination a * μ * w2
  have y7 : 0 < a * e := mul_pos (by linarith) x5
  have y8 : μ < 1 := m1.trans r1
  -- the only extreme corners
  have u2 : ∀ j, j ≠ 2 → (w * g) * turned a j 0 + (-1) * turned a j 1 < (w * g) * turned a 2 0 + (-1) * turned a 2 1 := by
    intro j hj
    fin_cases j <;> first | exact absurd rfl hj | (simp [turned, ← hw]; linarith)
  have u1 : ∀ j, j ≠ 1 → (-(w * g)) * turned a j 0 + (-1) * turned a j 1 < (-(w * g)) * turned a 1 0 + (-1) * turned a 1 1 := by
    intro j hj
    fin_cases j <;> first | exact absurd rfl hj | (simp [turned, ← hw]; linarith)
  have u5 : ∀ j, j ≠ 5 → (w * e) * turned a j 0 + 1 * turned a j 1 < (w * e) * turned a 5 0 + 1 * turned a 5 1 := by
    intro j hj
    fin_cases j <;> first | exact absurd rfl hj | (simp [turned, ← hw]; linarith)
  have u6 : ∀ j, j ≠ 6 → (-(w * e)) * turned a j 0 + 1 * turned a j 1 < (-(w * e)) * turned a 6 0 + 1 * turned a 6 1 := by
    intro j hj
    fin_cases j <;> first | exact absurd rfl hj | (simp [turned, ← hw]; linarith)
  have top : ∀ s : ℝ, s = μ ∨ s = -μ → ∀ i, (∀ j, (w * s) * turned a j 0 + 1 * turned a j 1 ≤ (w * s) * turned a i 0 + 1 * turned a i 1) →
      turned a i 2 ≠ 0 := by
    intro s hs i hi
    have := hi 0
    have w0 : w ≠ 0 := by rintro rfl; norm_num at w2
    have a0 : a ≠ 0 := by linarith
    rcases hs with rfl | rfl <;> fin_cases i <;> first
      | (simp [turned, ← hw, w0, a0]; done)
      | (exfalso; simp [turned, ← hw] at this; linarith)
  intro A B C D E F H
  have pick : ∀ i : Fin 8, turned a i 2 = 0 → ∀ m0 m1 : ℝ, (∀ j, j ≠ i → m0 * turned a j 0 + m1 * turned a j 1 < m0 * turned a i 0 + m1 * turned a i 1) →
      m0 * (E + A * turned a i 0 + B * turned a i 1) + m1 * (F + C * turned a i 0 + D * turned a i 1) ≤ 0 := by
    intro i hi m0 m1 hm
    obtain ⟨k, k1, k2, -⟩ := H m0 m1
    have : k = i := by
      by_contra hk
      exact absurd (k1 i) (not_le.2 (hm k hk))
    subst this
    exact k2 hi
  have z1 : turned a 1 2 = 0 := by simp [turned]
  have z2 : turned a 2 2 = 0 := by simp [turned]
  have z5 : turned a 5 2 = 0 := by simp [turned]
  have z6 : turned a 6 2 = 0 := by simp [turned]
  have r2 := pick 2 z2 _ _ u2
  have r1 := pick 1 z1 _ _ u1
  have r5 := pick 5 z5 _ _ u5
  have r6 := pick 6 z6 _ _ u6
  have t1 : 0 ≤ A * (w * μ) ^ 2 + (B + C) * (w * μ) * 1 + D * 1 ^ 2 := by
    obtain ⟨k, k1, -, k2⟩ := H (w * μ) 1
    exact k2 (top μ (Or.inl rfl) k k1)
  have t2 : 0 ≤ A * (w * -μ) ^ 2 + (B + C) * (w * -μ) * 1 + D * 1 ^ 2 := by
    obtain ⟨k, k1, -, k2⟩ := H (w * -μ) 1
    exact k2 (top (-μ) (Or.inr rfl) k k1)
  have t3 := mul_nonneg (by linarith : 0 ≤ 1 + a) (add_nonneg t1 t2)
  have sum : (w * g) * (E + A * turned a 2 0 + B * turned a 2 1) + (-1) * (F + C * turned a 2 0 + D * turned a 2 1)
      + ((-(w * g)) * (E + A * turned a 1 0 + B * turned a 1 1) + (-1) * (F + C * turned a 1 0 + D * turned a 1 1))
      + ((w * e) * (E + A * turned a 5 0 + B * turned a 5 1) + 1 * (F + C * turned a 5 0 + D * turned a 5 1))
      + ((-(w * e)) * (E + A * turned a 6 0 + B * turned a 6 1) + 1 * (F + C * turned a 6 0 + D * turned a 6 1))
      = (1 + a) * (A * (w * μ) ^ 2 + (B + C) * (w * μ) * 1 + D * 1 ^ 2 + (A * (w * -μ) ^ 2 + (B + C) * (w * -μ) * 1 + D * 1 ^ 2)) := by
    simp [turned, ← hw]
    rw [hg]
    ring
  obtain ⟨a2, b2⟩ := still_of_row H z2 u2 (by linarith)
  obtain ⟨a1, b1⟩ := still_of_row H z1 u1 (by linarith)
  obtain ⟨a5, b5⟩ := still_of_row H z5 u5 (by linarith)
  simp [turned, ← hw] at a1 b1 a2 b2 a5 b5
  have w0 : w ≠ 0 := by rintro rfl; norm_num at w2
  have A0 : A = 0 := by
    refine (mul_eq_zero.1 (?_ : A * w = 0)).resolve_right w0
    linarith
  have C0 : C = 0 := by
    refine (mul_eq_zero.1 (?_ : C * w = 0)).resolve_right w0
    linarith
  subst A0 C0
  have B0 : B = 0 := by
    refine (mul_eq_zero.1 (?_ : B * (1 + a) = 0)).resolve_right (by linarith)
    linarith
  have D0 : D = 0 := by
    refine (mul_eq_zero.1 (?_ : D * (1 + a) = 0)).resolve_right (by linarith)
    linarith
  subst B0 D0
  exact ⟨rfl, rfl, rfl, rfl, by linarith, by linarith⟩

/-! ### The symmetries -/

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- `G` is an orthogonal map that permutes the vertices. -/
def Sym (a : ℝ) (G : M₃) : Prop := G * Gᵀ = 1 ∧ ∃ σ : Fin 8 → Fin 8, σ.Surjective ∧ ∀ i, solid a (σ i) = G.toEuclideanLin (solid a i)

/-- The view is rigid, or it is the normal of a mirror. -/
def Good (a : ℝ) (u : ℝ³) : Prop :=
  RigidAt (solid a) u ∨ ∃ G, Sym a G ∧ ∃ c : ℝ, u = c • G.toEuclideanLin !₂[1, 1, 0]

theorem good_neg {a : ℝ} {u : ℝ³} (h : Good a u) : Good a (-u) := by
  rcases h with h | ⟨G, hG, c, rfl⟩
  · refine Or.inl fun ω τ hω => ?_
    obtain ⟨m, h1, h2⟩ := h ω τ hω
    exact ⟨m, by rw [inner_neg_right, h1, neg_zero], h2⟩
  · exact Or.inr ⟨G, hG, -c, by rw [neg_smul]⟩

theorem good_map {a : ℝ} {G : M₃} (hG : Sym a G) {s : ℝ} (hs : s ≠ 0)
    (hc : ∀ x y : ℝ³, cross (G.toEuclideanLin x) (G.toEuclideanLin y) = s • G.toEuclideanLin (cross x y)) {u : ℝ³} (h : Good a u) :
    Good a (G.toEuclideanLin u) := by
  obtain ⟨g1, σ, hσ, g2⟩ := hG
  have g1' : Gᵀ * G = 1 := mul_eq_one_comm.mp g1
  have hin : ∀ x y : ℝ³, ⟪G.toEuclideanLin x, G.toEuclideanLin y⟫ = ⟪x, y⟫ := by
    intro x y
    rw [← inner_transpose, ← MinimalityExtra.tel_mul, g1']; simp
  have inv : ∀ x : ℝ³, G.toEuclideanLin (Gᵀ.toEuclideanLin x) = x := by
    intro x; rw [← MinimalityExtra.tel_mul, g1]; simp
  rcases h with h | ⟨K, ⟨k1, ρ, hρ, k2⟩, c, rfl⟩
  · refine Or.inl fun ω τ hω => ?_
    obtain ⟨m, h1, h2⟩ := h (s • Gᵀ.toEuclideanLin ω) (Gᵀ.toEuclideanLin τ) (smul_ne_zero hs fun h0 => hω (by rw [← inv ω, h0, map_zero]))
    refine ⟨G.toEuclideanLin m, by rw [hin, h1], fun i hi => ?_⟩
    obtain ⟨i, rfl⟩ := hσ i
    have h3 := h2 i fun j => by have := hi (σ j); rwa [g2, g2, hin, hin] at this
    have e : cross ω (solid a (σ i)) + τ = G.toEuclideanLin (cross (s • Gᵀ.toEuclideanLin ω) (solid a i) + Gᵀ.toEuclideanLin τ) := by
      have e1 : cross (s • Gᵀ.toEuclideanLin ω) (solid a i) = s • cross (Gᵀ.toEuclideanLin ω) (solid a i) := by
        ext k; fin_cases k <;> simp [cross] <;> ring
      rw [map_add, inv, e1, map_smul, ← hc, inv, g2]
    rw [e, hin]
    exact h3
  · refine Or.inr ⟨G * K, ⟨?_, σ ∘ ρ, hσ.comp hρ, fun i => ?_⟩, c, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc K, k1, Matrix.one_mul, g1]
    · rw [Function.comp, g2, k2, MinimalityExtra.tel_mul]
    · rw [MinimalityExtra.tel_mul, map_smul]

theorem good_swap01 {a x y z : ℝ} (h : Good a !₂[x, y, z]) : Good a !₂[y, x, z] := by
  have := good_map (a := a) (G := !![0, 1, 0; 1, 0, 0; 0, 0, 1]) (s := -1) ⟨?_, ![0, 2, 1, 3, 4, 6, 5, 7], by decide, ?_⟩ (by norm_num) ?_ h
  · convert this using 1
    ext k; rw [tel_apply]; fin_cases k <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · intro i; ext k; rw [tel_apply]; fin_cases i <;> fin_cases k <;> simp [solid]
  · intro p q; ext k; simp only [cross, PiLp.smul_apply, tel_apply]; fin_cases k <;> simp

theorem good_swap12 {a x y z : ℝ} (h : Good a !₂[x, y, z]) : Good a !₂[x, z, y] := by
  have := good_map (a := a) (G := !![1, 0, 0; 0, 0, 1; 0, 1, 0]) (s := -1) ⟨?_, ![0, 1, 3, 2, 4, 5, 7, 6], by decide, ?_⟩ (by norm_num) ?_ h
  · convert this using 1
    ext k; rw [tel_apply]; fin_cases k <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · intro i; ext k; rw [tel_apply]; fin_cases i <;> fin_cases k <;> simp [solid]
  · intro p q; ext k; simp only [cross, PiLp.smul_apply, tel_apply]; fin_cases k <;> simp

theorem good_turn {a x y z : ℝ} (h : Good a !₂[x, y, z]) : Good a !₂[-x, -y, z] := by
  have := good_map (a := a) (G := !![-1, 0, 0; 0, -1, 0; 0, 0, 1]) (s := 1) ⟨?_, ![3, 2, 1, 0, 7, 6, 5, 4], by decide, ?_⟩ (by norm_num) ?_ h
  · convert this using 1
    ext k; rw [tel_apply]; fin_cases k <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · intro i; ext k; rw [tel_apply]; fin_cases i <;> fin_cases k <;> simp [solid]
  · intro p q; ext k; simp only [cross, PiLp.smul_apply, tel_apply]; fin_cases k <;> simp <;> ring

theorem good_neg2 {a x y z : ℝ} (h : Good a !₂[x, y, z]) : Good a !₂[x, y, -z] := by
  have := good_neg (good_turn h)
  convert this using 1
  ext k; fin_cases k <;> simp

/-- It is enough to look at the views with `0 ≤ z ≤ y ≤ x`. -/
theorem good_of_cone {a : ℝ} (H : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → 0 < x → Good a !₂[x, y, z]) {u : ℝ³} (hu : u ≠ 0) : Good a u := by
  have s1 : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → Good a !₂[x, y, z] := by
    intro x y z hx hy hz h
    have pos : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → 0 < x := by
      intro x y z h1 h2 h3 h
      rcases (h1.trans (h2.trans h3)).lt_or_eq with h4 | h4
      · exact h4
      · exact absurd h (by push Not; exact ⟨by linarith, by linarith, by linarith⟩)
    rcases le_total x y with a1 | a1 <;> rcases le_total y z with a2 | a2 <;> rcases le_total x z with a3 | a3
    · exact good_swap01 (good_swap12 (good_swap01 (H z y x hx a1 a2 (pos _ _ _ hx a1 a2 (by tauto)))))
    · exact good_swap01 (good_swap12 (good_swap01 (H z y x hx a1 a2 (pos _ _ _ hx a1 a2 (by tauto)))))
    · exact good_swap01 (good_swap12 (H y z x hx a3 a2 (pos _ _ _ hx a3 a2 (by tauto))))
    · exact good_swap01 (H y x z hz a3 a1 (pos _ _ _ hz a3 a1 (by tauto)))
    · exact good_swap12 (good_swap01 (H z x y hy a1 a3 (pos _ _ _ hy a1 a3 (by tauto))))
    · exact good_swap12 (H x z y hy a2 a3 (pos _ _ _ hy a2 a3 (by tauto)))
    · exact H x y z hz a2 a1 (pos _ _ _ hz a2 a1 (by tauto))
    · exact H x y z hz a2 a1 (pos _ _ _ hz a2 a1 (by tauto))
  have s2 : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → Good a !₂[x, y, z] := by
    intro x y z hx hy h
    rcases le_total 0 z with hz | hz
    · exact s1 x y z hx hy hz h
    · simpa using good_neg2 (s1 x y (-z) hx hy (by linarith) (by simpa using h))
  have s3 : ∀ x y z : ℝ, 0 ≤ x → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → Good a !₂[x, y, z] := by
    intro x y z hx h
    rcases le_total 0 y with hy | hy
    · exact s2 x y z hx hy h
    · simpa using good_swap12 (good_neg2 (good_swap12 (s2 x (-y) z hx (by linarith) (by simpa using h))))
  have s4 : ∀ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → Good a !₂[x, y, z] := by
    intro x y z h
    rcases le_total 0 x with hx | hx
    · exact s3 x y z hx h
    · have h2 := good_neg (s3 (-x) (-y) (-z) (by linarith) (by simpa using h))
      convert h2 using 1
      ext k; fin_cases k <;> simp
  have e : u = !₂[u 0, u 1, u 2] := by ext k; fin_cases k <;> simp
  rw [e]
  refine s4 _ _ _ ?_
  by_contra h
  push Not at h
  exact hu (by rw [e, h.1, h.2.1, h.2.2]; ext k; fin_cases k <;> simp)

/-! ### No passages close to the trivial position -/

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

local instance : FirstCountableTopology M₃ :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

/-- The coordinates of `turned`. -/
noncomputable def turn : M₃ := !![-(√2 / 2), √2 / 2, 0; 0, 0, 1; √2 / 2, √2 / 2, 0]

theorem half : √2 / 2 * (√2 / 2) = 1 / 2 := by
  have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  linarith

theorem turn_transpose_mul : turnᵀ * turn = 1 := by
  have := half
  ext i j; fin_cases i <;> fin_cases j <;> simp [turn, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith

theorem turned_eq (a : ℝ) (i : Fin 8) : turned a i = turn.toEuclideanLin (solid a i) := by
  ext k; rw [tel_apply]; fin_cases i <;> fin_cases k <;> simp [turned, turn, solid] <;> ring

/-- If every view is rigid or the normal of a mirror, and the condition at the normal holds, then the solid is not locally Rupert. -/
theorem not_isLocallyRupert {a : ℝ} (a0 : a ≠ 0) (hgood : ∀ u : ℝ³, u ≠ 0 → Good a u) (hal : MirrorView.RigidAlong (turned a)) :
    ¬ IsLocallyRupert (univ.image (solid a)) := by
  intro hL
  have key : ∀ k : ℕ, ∃ Ri ∈ SO3, ∃ Ro ∈ SO3, ∃ o, (∀ i j, |(Ri - Ro) i j| < 1 / ((k : ℝ) + 1)) ∧ Pass (solid a) Ri o Ro := by
    intro k
    obtain ⟨Ri, hRi, o, Ro, hRo, hd, -, hsub⟩ := hL _ (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
    exact ⟨Ri, hRi, Ro, hRo, o, hd, pass_of_subset hsub⟩
  choose Ri hRi Ro hRo o hd hp using key
  obtain ⟨R, hR, φ, hφ, lR⟩ := isCompact_SO3.tendsto_subseq hRo
  have hφ' := hφ.tendsto_atTop
  have ld : Tendsto (fun k => Ri k - Ro k) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact squeeze_zero_norm (fun k => (hd k i j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : ∀ i, view R i = R 2 i := fun i => by rw [view, tel_apply]; simp
  obtain ⟨r0, r1, r2⟩ := MirrorView.rows (mul_transpose_self_of_mem hR)
  have hRR := mul_transpose_self_of_mem hR
  have n22 : R 2 0 * R 2 0 + R 2 1 * R 2 1 + R 2 2 * R 2 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hRR 2) 2
  have n02 : R 0 0 * R 2 0 + R 0 1 * R 2 1 + R 0 2 * R 2 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hRR 0) 2
  have n12 : R 1 0 * R 2 0 + R 1 1 * R 2 1 + R 1 2 * R 2 2 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hRR 1) 2
  have hv0 : view R ≠ 0 := by
    intro h
    rw [← hv, ← hv, ← hv, h] at n22
    simp at n22
  rcases hgood _ hv0 with h | ⟨G, ⟨g1, σ, hσ, g2⟩, c, hc⟩
  · exact h.no_limit hR lR (w := fun _ => solid a) (fun _ => tendsto_const_nhds) (fun k => hRi _) (fun k => hRo _) (ld.comp hφ') fun k => hp _
  -- the view is the normal of a mirror
  let N : M₃ := G * turnᵀ
  have hN : N * Nᵀ = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc _ turn, turn_transpose_mul, Matrix.one_mul, g1]
  have orth : ∀ {M : M₃}, M ∈ SO3 → (M * N) * (M * N)ᵀ = 1 := by
    intro M hM
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc N, hN, Matrix.one_mul, mul_transpose_self_of_mem hM]
  have shN : ∀ (M : M₃) i, sh (M * N) (turned a i) = sh M (solid a (σ i)) := by
    intro M i
    have : (M * N).toEuclideanLin (turned a i) = M.toEuclideanLin (solid a (σ i)) := by
      rw [turned_eq, MinimalityExtra.tel_mul, MinimalityExtra.tel_mul, ← MinimalityExtra.tel_mul turnᵀ, turn_transpose_mul, g2]
      simp
    rw [sh, sh, this]
  have hc' : ∀ i, R 2 i = c * (G i 0 + G i 1) := fun i => by
    rw [← hv, hc]; simp only [PiLp.smul_apply, tel_apply]; simp
  have c0 : c ≠ 0 := by
    rintro rfl
    exact hv0 (by rw [hc, zero_smul])
  have col : ∀ i, R i 0 * R 2 0 + R i 1 * R 2 1 + R i 2 * R 2 2 = 0 → (R * N) i 2 = 0 := by
    intro i h
    rw [hc', hc', hc'] at h
    have : c * (R * N) i 2 = √2 / 2 * (R i 0 * (c * (G 0 0 + G 0 1)) + R i 1 * (c * (G 1 0 + G 1 1)) + R i 2 * (c * (G 2 0 + G 2 1))) := by
      simp [N, turn, Matrix.mul_apply, Fin.sum_univ_three]; ring
    rw [h, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left c0
  have lmul : ∀ {A : ℕ → M₃} {L : M₃}, Tendsto A atTop (𝓝 L) → Tendsto (fun k => A k * N) atTop (𝓝 (L * N)) := fun h => h.mul tendsto_const_nhds
  let ρ : Fin 8 → Fin 8 := ![3, 1, 2, 0, 7, 5, 6, 4]
  refine MirrorView.no_limit (v := turned a) (σ := ρ) ?_ hal (w := fun _ => turned a) (fun _ => tendsto_const_nhds) (fun _ i => ?_)
    (M := fun k => Ro (φ k) * N) (M' := fun k => Ri (φ k) * N) (L := R * N) (o := fun k => o (φ k)) (fun k => orth (hRo _)) (fun k => orth (hRi _))
    (lmul lR) (col 0 n02) (col 1 n12) ?_ (fun k m0 m1 i => ?_) (fun k h0 => ?_)
  · intro i hi
    have w0 : √2 ≠ 0 := by positivity
    fin_cases i <;> simp [turned, w0, a0, ρ] at hi ⊢
  · fin_cases i <;> simp [turned, ρ]
  · have := lmul (ld.comp hφ')
    simpa [Matrix.sub_mul] using this
  · by_cases hm : (!₂[m0, m1] : ℝ²) = 0
    · have e0 : m0 = 0 := by simpa using congrArg (fun x : ℝ² => x 0) hm
      have e1 : m1 = 0 := by simpa using congrArg (fun x : ℝ² => x 1) hm
      exact ⟨i, by simp [e0, e1]⟩
    · obtain ⟨j, hj⟩ := hp (φ k) _ hm (σ i)
      obtain ⟨j, rfl⟩ := hσ j
      refine ⟨j, ?_⟩
      rw [shN, shN]
      simp [PiLp.inner_apply, Fin.sum_univ_two] at hj
      linarith
  · -- a passage is not the trivial fit or its mirror image
    have e1 : o (φ k) = 0 := congrArg Prod.snd h0
    have e2 := MirrorView.eq_or_neg (orth (hRo (φ k))) (orth (hRi (φ k))) (congrArg Prod.fst h0)
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => ⟪(!₂[1, 0] : ℝ²), sh (Ro (φ k)) (solid a j)⟫
    obtain ⟨i, rfl⟩ := hσ i
    have m0 : (!₂[1, 0] : ℝ²) ≠ 0 := fun h => by simpa using congrArg (fun x : ℝ² => x 0) h
    rcases e2 with e2 | e2
    · obtain ⟨j, hj⟩ := hp (φ k) _ m0 (σ i)
      rw [e1, zero_add, ← shN, e2, shN] at hj
      exact absurd (hi j) (not_le.2 hj)
    · obtain ⟨j, hj⟩ := hp (φ k) _ m0 (σ (ρ i))
      rw [e1, zero_add, ← shN, e2 _ (turned a i) (by fin_cases i <;> simp [turned, ρ]) (by fin_cases i <;> simp [turned, ρ])
        (by fin_cases i <;> simp [turned, ρ]), shN] at hj
      exact absurd (hi j) (not_le.2 hj)

/-- For `1/2 ≤ a < 1/√3` only the views with `0 ≤ z ≤ y ≤ x` and `(1 - a) (x - y) ≤ 2 a z` are left. If they are rigid, except the normal
`(1, 1, 0)` of a mirror, then the solid is not locally Rupert. -/
theorem not_isLocallyRupert_of_views {a : ℝ} (h0 : 1 / 2 ≤ a) (h : 3 * a ^ 2 < 1)
    (H : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → 0 < x → (1 - a) * (x - y) ≤ 2 * a * z → ¬ (x = y ∧ z = 0) → Robust.RigidAt (solid a) !₂[x, y, z]) :
    ¬ IsLocallyRupert (univ.image (solid a)) := by
  refine not_isLocallyRupert (by linarith) (fun u hu => good_of_cone (fun x y z hz hy hx h1 => ?_) hu) (rigidAlong (by linarith) h)
  rcases lt_or_ge (2 * a * z) ((1 - a) * (x - y)) with h2 | h2
  · exact Or.inl (rigidAt_axis h0 (by nlinarith) hz hy h2)
  by_cases h3 : x = y ∧ z = 0
  · obtain ⟨rfl, rfl⟩ := h3
    refine Or.inr ⟨1, ⟨by simp, id, Function.surjective_id, fun i => by simp⟩, x, ?_⟩
    ext k; fin_cases k <;> simp
  · exact Or.inl (H x y z hz hy hx h1 h2 h3)

end TriakisTetrahedron
