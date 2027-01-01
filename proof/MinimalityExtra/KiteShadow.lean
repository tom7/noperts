module

public import MinimalityExtra.ContactSlide
public import MinimalityExtra.LeverPentagon
public import MinimalityExtra.ParallelogramShadow
public import MinimalityExtra.AnglesOfABipyramid
public import MinimalityExtra.AnEdgeAndOneMoreView
public import Minimality.InwardOpen
public import MinimalityExtra
public import MinimalityExtra.CappedOctahedron.Statements3

/-!
# A shadow with a mirror line

Proofs of `ShadowWithAMirrorLineIsRupert`, `KiteShadowIsRupert` and `ParallelogramShadowWithTwoSignsIsRupert`. The solid is arbitrary, and the passage is not close to the trivial one.

- `symmetric_inside`: If every corner of a set has its image in the set, for a mirror image or a half-turn, then the set is symmetric.
- `exists_passage`: The passage in coordinates. The outer picture is `(X + s D, Y)`, and the inner one is `(-X + s D, a Y + c (s X + D) + δ)`, where `D` is the depth. First choose `s`, then `a` and `c`, then `δ`.
- `isRupert_of_pairs`: The same for vectors. The points inside are described on the screen, so a flat solid is allowed.
- `isRupert_of_kite`: The kite. The midpoint of the side corners is between the other two, because the outline is convex.
- `ex_isRupert`: An example with 7 vertices.
- `isRupert_of_half_turn`: The parallelogram, with an explicit solution of the inequalities. This follows `SameShadow.isRupert_of_signs`, but the four corners can be in one plane.
- `ex2_isRupert`: An example with 7 vertices, where the corners of the parallelogram are in one plane.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Matrix

namespace MinimalityExtra.KiteShadow

open SlideCore (area)
open ContactSlide (mem_interior_of_path isRupert_of_frames)

/-! ### Points in the plane -/

/-- A point on a horizontal diagonal of a quadrilateral. -/
theorem mem_diagonal {S : Set (Fin 2 → ℝ)} (hS : Convex ℝ S) {a b p q r y a' b' : ℝ} (hA : ![a, a'] ∈ S) (hB : ![b, b'] ∈ S) (hP : ![p, y] ∈ S) (hQ : ![q, y] ∈ S)
    (h1 : a' < y) (h2 : y < b') (h3 : p < r) (h4 : r < q) : ![r, y] ∈ interior S := by
  refine mem_interior_of_path hS (M := 3) (v := ![![a, a'], ![q, y], ![b, b'], ![p, y], ![a, a']]) ?_ rfl ?_
  · intro k; fin_cases k <;> assumption
  · intro k
    fin_cases k
    · have := mul_pos (sub_pos.2 h1) (sub_pos.2 h4); simp [area]; linarith
    · have := mul_pos (sub_pos.2 h2) (sub_pos.2 h4); simp [area]; linarith
    · have := mul_pos (sub_pos.2 h2) (sub_pos.2 h3); simp [area]; linarith
    · have := mul_pos (sub_pos.2 h1) (sub_pos.2 h3); simp [area]; linarith

/-- A vertical segment from an inner point `![r, y]` to a point `![r, z]` of the set, without the end `z`. -/
theorem mem_vertical {S : Set (Fin 2 → ℝ)} (hS : Convex ℝ S) {r y z w : ℝ} (hy : ![r, y] ∈ interior S) (hz : ![r, z] ∈ S) (h : (y ≤ w ∧ w < z) ∨ (z < w ∧ w ≤ y)) : ![r, w] ∈ interior S := by
  have hne : z - y ≠ 0 := by rcases h with h | h <;> intro e <;> linarith
  have h0 : 0 ≤ (w - y) / (z - y) := by
    rcases h with h | h
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg_of_nonpos (by linarith) (by linarith)
  have h1 : 0 < (z - w) / (z - y) := by
    rcases h with h | h
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have h2 := hS.combo_interior_self_mem_interior hy hz h1 h0 (by field_simp; ring)
  convert h2 using 1
  ext i; fin_cases i <;> simp <;> field_simp <;> ring

/-- Inner points stay inside if everything moves a little. -/
theorem eventually_inside {ι : Type*} [Finite ι] {p : ℝ → Fin 2 → ℝ} {v : ℝ → ι → Fin 2 → ℝ} (hp : Continuous p) (hv : ∀ i, Continuous fun s => v s i) (h : p 0 ∈ interior (convexHull ℝ (Set.range (v 0)))) :
    ∀ᶠ s in 𝓝 (0 : ℝ), p s ∈ interior (convexHull ℝ (Set.range (v s))) := by
  let T := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have key : ∀ s, T (p s) ∈ interior (convexHull ℝ (Set.range fun i => T (v s i))) ↔ p s ∈ interior (convexHull ℝ (Set.range (v s))) := by
    intro s
    have e1 : convexHull ℝ (Set.range fun i => T (v s i)) = T '' convexHull ℝ (Set.range (v s)) := by
      have := LinearMap.image_convexHull (T.toLinearEquiv : (Fin 2 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (Set.range (v s))
      rw [← Set.range_comp] at this
      exact this.symm
    have e2 := T.toHomeomorph.image_interior (convexHull ℝ (Set.range (v s)))
    change T '' _ = interior (T '' _) at e2
    rw [e1, ← e2]
    exact T.injective.mem_set_image
  have := Minimality.eventually_mem_interior_convexHull (p := fun s => T (p s)) (v := fun s i => T (v s i)) (a := 0) (T.continuous.comp hp).continuousAt
    (fun i => (T.continuous.comp (hv i)).continuousAt) ((key 0).2 h)
  filter_upwards [this] with s hs using (key s).1 hs

/-- The mirror image of a point of the plane. -/
def flip : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun z := ![-z 0, z 1]
  map_add' a b := by ext i; fin_cases i <;> simp; ring
  map_smul' a b := by ext i; fin_cases i <;> simp

theorem flip_flip (z : Fin 2 → ℝ) : flip (flip z) = z := by ext i; fin_cases i <;> simp [flip]

theorem flip_continuous : Continuous flip := flip.continuous_of_finiteDimensional

/-- Let `f` be an affine map with `f (f z) = z`. If every point is strictly inside or has its image in the set, then the whole hull is symmetric. -/
theorem symmetric_inside {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E →ᵃ[ℝ] E} (hf : Continuous f) (ff : ∀ z, f (f z) = z) {z : ι → E}
    (h : ∀ i, z i ∈ interior (convexHull ℝ (Set.range z)) ∨ ∃ j, z j = f (z i)) {w : E} (hw : w ∈ interior (convexHull ℝ (Set.range z))) : f w ∈ interior (convexHull ℝ (Set.range z)) := by
  cases subsingleton_or_nontrivial E with
  | inl _ => rwa [Subsingleton.elim (f w) w]
  | inr _ =>
  set S := convexHull ℝ (Set.range z)
  have hc : IsCompact S := (Set.finite_range z).isCompact_convexHull ℝ
  have hS : Convex ℝ S := convex_convexHull ℝ _
  have sub : S ⊆ f ⁻¹' S := by
    rw [← closure_convexHull_extremePoints hc hS]
    refine closure_minimal (convexHull_min ?_ ?_) (isClosed_closure.preimage hf)
    · rw [closure_convexHull_extremePoints hc hS]
      intro a ha
      obtain ⟨i, rfl⟩ := extremePoints_convexHull_subset ha
      rcases h i with h | ⟨j, hj⟩
      · exact absurd ha (Set.disjoint_left.1 (disjoint_interior_extremePoints _) h)
      · change f (z i) ∈ S
        rw [← hj]; exact subset_convexHull ℝ _ ⟨j, rfl⟩
    · exact (convex_convexHull ℝ _).closure.affine_preimage f
  refine interior_maximal (s := S) (t := f ⁻¹' interior S) (fun a ha => ?_) (isOpen_interior.preimage hf) ?_
  · have := sub (interior_subset ha)
    rwa [Set.mem_preimage, ff] at this
  · rw [Set.mem_preimage, ff]; exact hw

/-! ### The passage, in coordinates -/

/-- The coordinates of the points are `X`, `Y` on the screen and the depth `D`. The outer picture is `(X + s D, Y)` and the inner one is `(-X + s D, a Y + c (s X + D) + δ)`. -/
theorem exists_passage {ι : Type*} [Finite ι] {X Y D : ι → ℝ} {k n : ι} (Xk : X k = 0) (Yk : Y k = 0) (Dk : D k = 0) (Xn : X n = 0)
    (h : ∀ i, i ≠ k → i ≠ n → ![-X i, Y i] ∈ interior (convexHull ℝ (Set.range fun j => ![X j, Y j])) ∨ ∃ j, X j = -X i ∧ Y j = Y i ∧ 0 < Y i ∧ Y i < Y n ∧ 0 < X i * (D i - D j))
    {i₀ j₀ : ι} (X0 : 0 < X i₀) (Xj : X j₀ = -X i₀) (Yj : Y j₀ = Y i₀) (Y0 : 0 < Y i₀) (Y1 : Y i₀ < Y n) :
    ∃ s a c δ : ℝ, a ^ 2 + c ^ 2 * (1 + s ^ 2) = 1 ∧ ∀ i, ![-X i + s * D i, a * Y i + c * (s * X i + D i) + δ] ∈ interior (convexHull ℝ (Set.range fun j => ![X j + s * D j, Y j])) := by
  have cont2 : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → Continuous fun s => ![f s, g s] := fun hf hg => by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simpa
  -- the common turn
  obtain ⟨s, s0, s1, l1, l2, l3, l4⟩ : ∃ s : ℝ, 0 < s ∧ (∀ i, ![-X i, Y i] ∈ interior (convexHull ℝ (Set.range fun j => ![X j, Y j])) →
      ![-X i + s * D i, Y i] ∈ interior (convexHull ℝ (Set.range fun j => ![X j + s * D j, Y j]))) ∧
      -X i₀ + s * D j₀ < 0 ∧ 0 < X i₀ + s * D i₀ ∧ -X i₀ + s * D j₀ < s * D n ∧ s * D n < X i₀ + s * D i₀ := by
    have lt : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → f 0 < g 0 → ∀ᶠ s in 𝓝 (0 : ℝ), f s < g s := fun hf hg h => hf.continuousAt.eventually_lt hg.continuousAt h
    have e1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, ![-X i, Y i] ∈ interior (convexHull ℝ (Set.range fun j => ![X j, Y j])) →
        ![-X i + s * D i, Y i] ∈ interior (convexHull ℝ (Set.range fun j => ![X j + s * D j, Y j])) := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : ![-X i, Y i] ∈ interior (convexHull ℝ (Set.range fun j => ![X j, Y j]))
      · have := eventually_inside (p := fun s => ![-X i + s * D i, Y i]) (v := fun s j => ![X j + s * D j, Y j]) (cont2 (by fun_prop) (by fun_prop)) (fun j => cont2 (by fun_prop) (by fun_prop)) (by simpa using hi)
        filter_upwards [this] with s hs _ using hs
      · exact Eventually.of_forall fun s h => absurd h hi
    have e2 := lt (f := fun s => -X i₀ + s * D j₀) (g := fun _ => 0) (by fun_prop) (by fun_prop) (by simpa using X0)
    have e3 := lt (f := fun _ => 0) (g := fun s => X i₀ + s * D i₀) (by fun_prop) (by fun_prop) (by simpa using X0)
    have e4 := lt (f := fun s => -X i₀ + s * D j₀) (g := fun s => s * D n) (by fun_prop) (by fun_prop) (by simpa using X0)
    have e5 := lt (f := fun s => s * D n) (g := fun s => X i₀ + s * D i₀) (by fun_prop) (by fun_prop) (by simpa using X0)
    obtain ⟨s, h, s0⟩ := (((e1.and (e2.and (e3.and (e4.and e5)))).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
    exact ⟨s, s0, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  set S := convexHull ℝ (Set.range fun j => ![X j + s * D j, Y j]) with hSdef
  have hS : Convex ℝ S := convex_convexHull ℝ _
  have mem : ∀ j, ![X j + s * D j, Y j] ∈ S := fun j => subset_convexHull ℝ _ ⟨j, rfl⟩
  have mk : ![(0 : ℝ), 0] ∈ S := by simpa [Xk, Yk, Dk] using mem k
  have mn : ![s * D n, Y n] ∈ S := by simpa [Xn] using mem n
  have mj : ![-X i₀ + s * D j₀, Y i₀] ∈ S := by rw [← Xj, ← Yj]; exact mem j₀
  have in1 : ∀ i, i ≠ k → i ≠ n → ![-X i + s * D i, Y i] ∈ interior S := by
    intro i ik ne
    rcases h i ik ne with h | ⟨j, h1, h2, h3, h4, h5⟩
    · exact s1 i h
    · have pj : ![-X i + s * D j, Y i] ∈ S := by rw [← h1, ← h2]; exact mem j
      rcases lt_trichotomy (X i) 0 with hi | hi | hi
      · have := mul_pos s0 (sub_pos.2 (show D i < D j by have := neg_of_mul_pos_right h5 hi.le; linarith))
        exact mem_diagonal hS mk mn (mem i) pj h3 h4 (by linarith) (by linarith)
      · rw [hi, zero_mul] at h5; exact absurd h5 (lt_irrefl _)
      · have := mul_pos s0 (pos_of_mul_pos_right h5 hi.le)
        exact mem_diagonal hS mk mn pj (mem i) h3 h4 (by linarith) (by linarith)
  have ck : ![(0 : ℝ), Y i₀] ∈ interior S := mem_diagonal hS mk mn mj (mem i₀) Y0 Y1 l1 l2
  have cn : ![s * D n, Y i₀] ∈ interior S := mem_diagonal hS mk mn mj (mem i₀) Y0 Y1 l3 l4
  -- the tilt
  have w0 : 0 < 1 + s ^ 2 := by positivity
  obtain ⟨ε, ε1, ε2⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ε * D n ≤ 0 := by
    rcases le_total (D n) 0 with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  let a : ℝ → ℝ := fun t => (1 - t ^ 2) / (1 + t ^ 2)
  let c : ℝ → ℝ := fun t => ε * (2 * t / (1 + t ^ 2)) / √(1 + s ^ 2)
  have ha : Continuous a := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity
  have hc : Continuous c := by
    refine Continuous.div_const (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity)) _
  have a0 : a 0 = 1 := by simp [a]
  have c0 : c 0 = 0 := by simp [c]
  have unit : ∀ t, a t ^ 2 + c t ^ 2 * (1 + s ^ 2) = 1 := by
    intro t
    have : c t ^ 2 * (1 + s ^ 2) = (2 * t / (1 + t ^ 2)) ^ 2 := by
      simp only [c]; rw [div_pow, mul_pow, ε1, Real.sq_sqrt w0.le]; field_simp
    rw [this]; simp only [a]; field_simp; ring
  obtain ⟨t, t1⟩ : ∃ t, ∀ i, i ≠ k → ![-X i + s * D i, a t * Y i + c t * (s * X i + D i)] ∈ interior S := by
    have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, i ≠ k → ![-X i + s * D i, a t * Y i + c t * (s * X i + D i)] ∈ interior S := by
      refine eventually_all.2 fun i => ?_
      by_cases ik : i = k
      · exact Eventually.of_forall fun _ h => absurd ik h
      by_cases ne : i = n
      · subst ne
        have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), Y i₀ < a t * Y i + c t * (s * X i + D i) :=
          continuousAt_const.eventually_lt (by fun_prop) (by simpa [a0, c0] using Y1)
        filter_upwards [e2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h1 (h2 : 0 < t) _
        have k1 : a t < 1 := by simp only [a]; rw [div_lt_one (by positivity)]; linarith [pow_pos h2 2]
        have k2 : c t * D i ≤ 0 := by
          have e : c t * D i = (ε * D i) * ((2 * t / (1 + t ^ 2)) / √(1 + s ^ 2)) := by simp only [c]; ring
          rw [e]; exact mul_nonpos_of_nonpos_of_nonneg ε2 (by positivity)
        have k3 := mul_lt_mul_of_pos_right k1 (Y0.trans Y1)
        rw [Xn] at h1 ⊢
        rw [neg_zero, zero_add]
        exact mem_vertical hS cn mn (.inl ⟨h1.le, by linarith⟩)
      · have : ContinuousAt (fun t => ![-X i + s * D i, a t * Y i + c t * (s * X i + D i)]) 0 := (cont2 (by fun_prop) (by fun_prop)).continuousAt
        have := this.preimage_mem_nhds (isOpen_interior.mem_nhds (show _ ∈ interior S by simpa [a0, c0] using in1 i ik ne))
        filter_upwards [nhdsWithin_le_nhds this] with t ht _ using ht
    exact e1.exists
  -- the shift
  have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i, ![-X i + s * D i, a t * Y i + c t * (s * X i + D i) + δ] ∈ interior S := by
    refine eventually_all.2 fun i => ?_
    by_cases ik : i = k
    · subst ik
      filter_upwards [Ioo_mem_nhdsGT Y0] with δ hδ
      have := mem_vertical hS ck mk (.inr ⟨hδ.1, hδ.2.le⟩)
      simpa [Xk, Yk, Dk] using this
    · have : ContinuousAt (fun δ : ℝ => ![-X i + s * D i, a t * Y i + c t * (s * X i + D i) + δ]) 0 := (cont2 (by fun_prop) (by fun_prop)).continuousAt
      have := this.preimage_mem_nhds (isOpen_interior.mem_nhds (show _ ∈ interior S by simpa using t1 i ik))
      exact nhdsWithin_le_nhds this
  obtain ⟨δ, hδ⟩ := e1.exists
  exact ⟨s, a t, c t, δ, unit t, hδ⟩

/-! ### Vectors -/

/-- The picture of a point on a screen with the axes `n`, `e` and the origin `K`. -/
noncomputable def pic (K n e p : ℝ³) : Fin 2 → ℝ := ![⟪n, p - K⟫, ⟪e, p - K⟫]

/-- The theorem for a frame of unit vectors. The points inside are described on the screen, so the solid can also be flat. One pair `i₀`, `j₀` is given. -/
theorem isRupert_of_pairs {ι : Type*} [Fintype ι] {x : ι → ℝ³} {k m : ι} {u e n : ℝ³} (uu : ⟪u, u⟫ = 1) (ee : ⟪e, e⟫ = 1) (nn : ⟪n, n⟫ = 1) (eu : ⟪e, u⟫ = 0) (nu : ⟪n, u⟫ = 0) (ne : ⟪n, e⟫ = 0)
    (hN : ⟪n, x m - x k⟫ = 0)
    (h : ∀ i, i ≠ k → i ≠ m → pic (x k) n e (x i) ∈ interior (convexHull ℝ (Set.range fun j => pic (x k) n e (x j))) ∨
      ∃ j, ⟪n, (x i - x k) + (x j - x k)⟫ = 0 ∧ ⟪e, x i - x j⟫ = 0 ∧ ⟪e, x k⟫ < ⟪e, x i⟫ ∧ ⟪e, x i⟫ < ⟪e, x m⟫ ∧ 0 < ⟪n, x i - x j⟫ * ⟪u, x i - x j⟫)
    {i₀ j₀ : ι} (p1 : ⟪n, (x i₀ - x k) + (x j₀ - x k)⟫ = 0) (p2 : ⟪e, x i₀ - x j₀⟫ = 0) (p3 : ⟪e, x k⟫ < ⟪e, x i₀⟫) (p4 : ⟪e, x i₀⟫ < ⟪e, x m⟫) (p5 : ⟪n, x i₀ - x j₀⟫ ≠ 0) :
    IsRupert (univ.image x) := by
  set X : ι → ℝ := fun i => ⟪n, x i - x k⟫ with hX
  set Y : ι → ℝ := fun i => ⟪e, x i - x k⟫ with hY
  set D : ι → ℝ := fun i => ⟪u, x i - x k⟫ with hD
  have sX : ∀ i j, ⟪n, x i - x j⟫ = X i - X j := fun i j => by simp only [hX, inner_sub_right]; ring
  have sY : ∀ i j, ⟪e, x i - x j⟫ = Y i - Y j := fun i j => by simp only [hY, inner_sub_right]; ring
  have sD : ∀ i j, ⟪u, x i - x j⟫ = D i - D j := fun i j => by simp only [hD, inner_sub_right]; ring
  have aX : ∀ i j, ⟪n, (x i - x k) + (x j - x k)⟫ = X i + X j := fun i j => inner_add_right _ _ _
  have lY : ∀ i j, ⟪e, x i⟫ < ⟪e, x j⟫ ↔ Y i < Y j := fun i j => by simp only [hY, inner_sub_right, sub_lt_sub_iff_right]
  have Xk : X k = 0 := by simp [hX]
  have Yk : Y k = 0 := by simp [hY]
  have Dk : D k = 0 := by simp [hD]
  have Xm : X m = 0 := hN
  simp only [sX, sY, sD, aX, lY, Yk] at h p1 p2 p3 p4 p5
  change ∀ i, i ≠ k → i ≠ m → ![X i, Y i] ∈ interior (convexHull ℝ (Set.range fun j => ![X j, Y j])) ∨ _ at h
  have h' : ∀ i, i ≠ k → i ≠ m → ![-X i, Y i] ∈ interior (convexHull ℝ (Set.range fun j => ![X j, Y j])) ∨ ∃ j, X j = -X i ∧ Y j = Y i ∧ 0 < Y i ∧ Y i < Y m ∧ 0 < X i * (D i - D j) := by
    intro i ik im
    rcases h i ik im with h1 | ⟨j, h1, h2, h3, h4, h5⟩
    · left
      have := symmetric_inside (f := flip.toAffineMap) flip_continuous flip_flip (z := fun j => ![X j, Y j]) (fun i => ?_) h1
      · simpa [flip] using this
      · by_cases ik : i = k
        · exact .inr ⟨k, by subst ik; ext l; fin_cases l <;> simp [flip, Xk]⟩
        by_cases im : i = m
        · exact .inr ⟨m, by subst im; ext l; fin_cases l <;> simp [flip, Xm]⟩
        rcases h i ik im with h1 | ⟨j, h1, h2, -⟩
        · exact .inl h1
        · refine .inr ⟨j, ?_⟩
          ext l; fin_cases l
          · simp [flip]; linarith
          · simp [flip]; linarith
    · refine .inr ⟨j, by linarith, by linarith, h3, h4, ?_⟩
      have e : X i - X j = 2 * X i := by linarith
      rw [e] at h5; linarith
  have main : ∃ s a c δ : ℝ, a ^ 2 + c ^ 2 * (1 + s ^ 2) = 1 ∧ ∀ i, ![-X i + s * D i, a * Y i + c * (s * X i + D i) + δ] ∈ interior (convexHull ℝ (Set.range fun j => ![X j + s * D j, Y j])) := by
    rcases lt_trichotomy (X i₀) 0 with hi | hi | hi
    · exact exists_passage Xk Yk Dk Xm h' (i₀ := j₀) (j₀ := i₀) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    · exact absurd (by linarith) p5
    · exact exists_passage Xk Yk Dk Xm h' (i₀ := i₀) (j₀ := j₀) hi (by linarith) (by linarith) p3 p4
  obtain ⟨s, a, c, δ, h1, h2⟩ := main
  have un : ⟪u, n⟫ = 0 := by rw [real_inner_comm]; exact nu
  have ue : ⟪u, e⟫ = 0 := by rw [real_inner_comm]; exact eu
  have en : ⟪e, n⟫ = 0 := by rw [real_inner_comm]; exact ne
  have hf : ∀ i j, ⟪![n, e, u] i, ![n, e, u] j⟫ = if i = j then (1 : ℝ) else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> first | exact nn | exact ee | exact uu | exact ne | exact nu | exact en | exact eu | exact un | exact ue
  refine isRupert_of_frames hf hf (x₀ := x k) (y₀ := x k) (cin := fun i => ![X i, Y i, D i]) (cout := fun i => ![X i, Y i, D i]) ?_ ?_
    (P₁ := !![1, 0, s; 0, 1, 0]) (P₂ := !![-1, 0, s; c * s, a, c]) ?_ ![0, δ] ?_
  · intro i l; fin_cases l <;> rfl
  · intro i l; fin_cases l <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  · intro i
    have e1 : (fun j => !![1, 0, s; 0, 1, 0] *ᵥ ![X j, Y j, D j]) = fun j => ![X j + s * D j, Y j] := by
      funext j; ext l; fin_cases l <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have e2 : !![-1, 0, s; c * s, a, c] *ᵥ ![X i, Y i, D i] + ![0, δ] = ![-X i + s * D i, a * Y i + c * (s * X i + D i) + δ] := by
      ext l; fin_cases l <;> simp <;> ring
    rw [e1, e2]; exact h2 i

/-- If all points except `K` and `N` are strictly inside, then there are no other points. -/
theorem exists_outer {V : Finset ℝ³} {K N u n : ℝ³} (hK : K ∈ V) (n0 : n ≠ 0) (nu : ⟪n, u⟫ = 0) (hN : ⟪n, N - K⟫ = 0) (h : ∃ p ∈ V, p ≠ K ∧ p ≠ N) :
    ∃ p ∈ V, p ≠ K ∧ p ≠ N ∧ ¬ ∃ t : ℝ, p + t • u ∈ interior (convexHull ℝ (V : Set ℝ³)) := by
  by_contra hno
  push Not at hno
  have up : ∀ v : ℝ³, v ≠ 0 → ⟪v, u⟫ = 0 → ⟪v, N - K⟫ = 0 → ∀ p ∈ V, p ≠ K → p ≠ N → ⟪v, p⟫ < ⟪v, K⟫ := by
    intro v v0 vu vN
    -- a point inside is not the highest one
    have low : ∀ p ∈ V, p ≠ K → p ≠ N → ∃ q ∈ V, ⟪v, p⟫ < ⟪v, q⟫ := by
      intro p hp pK pN
      obtain ⟨t, ht⟩ := hno p hp pK pN
      by_contra hq
      push Not at hq
      have c1 : ContinuousAt (fun r : ℝ => p + t • u + r • v) 0 := by fun_prop
      have c2 := c1.preimage_mem_nhds (isOpen_interior.mem_nhds (show _ ∈ interior (convexHull ℝ (V : Set ℝ³)) by simpa using ht))
      obtain ⟨r, hr, r0⟩ := ((show ∀ᶠ r in 𝓝[>] (0 : ℝ), _ from nhdsWithin_le_nhds c2).and self_mem_nhdsWithin).exists
      have hsub : convexHull ℝ (V : Set ℝ³) ⊆ {z | ⟪v, z⟫ ≤ ⟪v, p⟫} := convexHull_min (fun q hq' => hq q hq') (convex_halfSpace_le (innerSL ℝ v).isLinear _)
      have := hsub (interior_subset hr)
      simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right, vu] at this
      have := mul_pos (show 0 < r from r0) (real_inner_self_pos.2 v0)
      linarith
    obtain ⟨q, hq, hmax⟩ := V.exists_max_image (fun q => ⟪v, q⟫) ⟨K, hK⟩
    have qK : ⟪v, q⟫ = ⟪v, K⟫ := by
      by_cases h1 : q = K
      · rw [h1]
      by_cases h2 : q = N
      · rw [inner_sub_right] at vN; rw [h2]; linarith
      obtain ⟨r, hr, h3⟩ := low q hq h1 h2
      exact absurd (hmax r hr) (not_le.2 h3)
    intro p hp pK pN
    obtain ⟨r, hr, h3⟩ := low p hp pK pN
    linarith [hmax r hr]
  obtain ⟨p, hp, pK, pN⟩ := h
  have h1 := up n n0 nu hN p hp pK pN
  have h2 := up (-n) (neg_ne_zero.2 n0) (by rw [inner_neg_left, nu, neg_zero]) (by rw [inner_neg_left, hN, neg_zero]) p hp pK pN
  rw [inner_neg_left, inner_neg_left] at h2
  linarith

/-- A vector of length 1. -/
theorem exists_unit {v : ℝ³} (h : v ≠ 0) : ∃ c : ℝ, 0 < c ∧ ⟪c • v, c • v⟫ = 1 := by
  refine ⟨‖v‖⁻¹, inv_pos.2 (norm_pos_iff.2 h), ?_⟩
  rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h), one_pow]

/-- A point inside the shadow is an inner point of the picture. -/
theorem pic_inside {V : Finset ℝ³} {K u e n p : ℝ³} (ee : ⟪e, e⟫ = 1) (nn : ⟪n, n⟫ = 1) (eu : ⟪e, u⟫ = 0) (nu : ⟪n, u⟫ = 0) (ne : ⟪n, e⟫ = 0) (h : ∃ t : ℝ, p + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) :
    pic K n e p ∈ interior (convexHull ℝ (Set.range fun q : V => pic K n e q)) := by
  obtain ⟨t, ht⟩ := h
  have en : ⟪e, n⟫ = 0 := by rw [real_inner_comm]; exact ne
  let g : (Fin 2 → ℝ) → ℝ³ := fun z => p + t • u + (z 0 - ⟪n, p - K⟫) • n + (z 1 - ⟪e, p - K⟫) • e
  have hg : Continuous g := by fun_prop
  refine interior_maximal (t := g ⁻¹' interior (convexHull ℝ (V : Set ℝ³))) (fun z hz => ?_) (isOpen_interior.preimage hg) (by simpa [g, pic] using ht)
  have hsub : convexHull ℝ (V : Set ℝ³) ⊆ {q | pic K n e q ∈ convexHull ℝ (Set.range fun q : V => pic K n e q)} := by
    refine convexHull_min (fun q hq => subset_convexHull ℝ _ ⟨⟨q, hq⟩, rfl⟩) ?_
    intro q hq r hr a b a0 b0 ab
    rw [Set.mem_ofPred_eq] at hq hr ⊢
    have := convex_convexHull ℝ (Set.range fun q : V => pic K n e q) hq hr a0 b0 ab
    convert this using 1
    have eK : ∀ w : ℝ³, ⟪w, K⟫ = a * ⟪w, K⟫ + b * ⟪w, K⟫ := fun w => by rw [← add_mul, ab, one_mul]
    ext l; fin_cases l
    · simp only [pic, inner_sub_right, inner_add_right, real_inner_smul_right]; simp; linarith [eK n]
    · simp only [pic, inner_sub_right, inner_add_right, real_inner_smul_right]; simp; linarith [eK e]
  have := hsub (interior_subset hz)
  have e1 : pic K n e (g z) = z := by
    ext l; fin_cases l <;>
    · simp only [pic, g, inner_sub_right, inner_add_right, real_inner_smul_right, nn, ee, ne, en, eu, nu]; simp; ring
  rwa [Set.mem_ofPred_eq, e1] at this

/-! ### The kite -/

/-- A point strictly on one side of all four sides of a quadrilateral, in vectors. `n`, `e` are the axes of the screen. -/
theorem quad_inside {m : ℕ} {x : Fin m → ℝ³} {u e n : ℝ³} {K L N M : Fin m} {κ σ : ℝ} (hκ : ∀ p q : ℝ³, ⟪n, p⟫ * ⟪e, q⟫ - ⟪e, p⟫ * ⟪n, q⟫ = κ * det3 p q u) (κ0 : κ ≠ 0)
    (hσ : ∀ i j, j ≠ ![K, L, N, M] i → j ≠ ![K, L, N, M] (i + 1) → 0 < σ * LeverPentagon.S x u (![K, L, N, M] i) (![K, L, N, M] (i + 1)) j) {j : Fin m}
    (jK : j ≠ K) (jL : j ≠ L) (jN : j ≠ N) (jM : j ≠ M) : pic (x K) n e (x j) ∈ interior (convexHull ℝ (Set.range fun j => pic (x K) n e (x j))) := by
  have ha : ∀ a b c, area (pic (x K) n e (x a)) (pic (x K) n e (x b)) (pic (x K) n e (x c)) = κ * LeverPentagon.S x u a b c := by
    intro a b c
    rw [LeverPentagon.S, ← hκ]
    simp only [area, pic, inner_sub_right]; simp
  have flip : ∀ a b s : Fin 2 → ℝ, area b a s = -area a b s := fun a b s => by simp only [area]; ring
  have h0 := hσ 0 j jK jL
  have h1 := hσ 1 j jL jN
  have h2 := hσ 2 j jN jM
  have h3 := hσ 3 j jM jK
  change 0 < σ * LeverPentagon.S x u K L j at h0
  change 0 < σ * LeverPentagon.S x u L N j at h1
  change 0 < σ * LeverPentagon.S x u N M j at h2
  change 0 < σ * LeverPentagon.S x u M K j at h3
  have s0 : σ ≠ 0 := by rintro rfl; simp at h0
  have mem : ∀ a, pic (x K) n e (x a) ∈ convexHull ℝ (Set.range fun j => pic (x K) n e (x j)) := fun a => subset_convexHull ℝ _ ⟨a, rfl⟩
  rcases lt_or_gt_of_ne (mul_ne_zero κ0 s0) with hs | hs
  · have t : ∀ {S : ℝ}, 0 < σ * S → 0 < -(κ * S) := fun {S} h => by
      have := mul_neg_of_neg_of_pos hs h
      have e : κ * σ * (σ * S) = σ ^ 2 * (κ * S) := by ring
      rw [e] at this
      exact neg_pos.2 (neg_of_mul_neg_right this (sq_nonneg σ))
    refine mem_interior_of_path (convex_convexHull ℝ _) (M := 3) (v := fun i => pic (x K) n e (x (![K, M, N, L, K] i))) (fun i => mem _) rfl fun i => ?_
    fin_cases i
    · exact lt_of_lt_of_eq (t h3) (by rw [← ha, ← flip]; rfl)
    · exact lt_of_lt_of_eq (t h2) (by rw [← ha, ← flip]; rfl)
    · exact lt_of_lt_of_eq (t h1) (by rw [← ha, ← flip]; rfl)
    · exact lt_of_lt_of_eq (t h0) (by rw [← ha, ← flip]; rfl)
  · have t : ∀ {S : ℝ}, 0 < σ * S → 0 < κ * S := fun {S} h => by
      have := mul_pos hs h
      have e : κ * σ * (σ * S) = σ ^ 2 * (κ * S) := by ring
      rw [e] at this
      exact pos_of_mul_pos_right this (sq_nonneg σ)
    refine mem_interior_of_path (convex_convexHull ℝ _) (M := 3) (v := fun i => pic (x K) n e (x (![K, L, N, M, K] i))) (fun i => mem _) rfl fun i => ?_
    fin_cases i
    · exact lt_of_lt_of_eq (t h0) (ha _ _ _).symm
    · exact lt_of_lt_of_eq (t h1) (ha _ _ _).symm
    · exact lt_of_lt_of_eq (t h2) (ha _ _ _).symm
    · exact lt_of_lt_of_eq (t h3) (ha _ _ _).symm

theorem inner_cross (a b c : ℝ³) : ⟪cross a b, c⟫ = det3 c a b := by simp [cross, det3, PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- The area on the screen is a determinant. -/
theorem area_frame {e u : ℝ³} (eu : ⟪e, u⟫ = 0) (ee : ⟪e, e⟫ = 1) (p q : ℝ³) : ⟪cross e u, p⟫ * ⟪e, q⟫ - ⟪e, p⟫ * ⟪cross e u, q⟫ = 1 * det3 p q u := by
  simp only [cross, det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at eu ee ⊢
  linear_combination (norm := (simp only [det3]; ring)) (det3 p q u) * ee - (det3 p q e) * eu


/-- The kite, for a view of length 1. -/
theorem isRupert_of_kite {m : ℕ} {x : Fin m → ℝ³} {u : ℝ³} {K L N M : Fin m} (uu : ⟪u, u⟫ = 1) (hi : Function.Injective ![K, L, N, M]) (ho : HasOutline x u ![K, L, N, M])
    (h1 : ⟪x L - x M, x N - x K⟫ = ⟪x L - x M, u⟫ * ⟪x N - x K, u⟫) (h2 : det3 ((x L - x K) + (x M - x K)) (x N - x K) u = 0) (h3 : ⟪u, x L⟫ ≠ ⟪u, x M⟫) : IsRupert (univ.image x) := by
  obtain ⟨σ, hσ⟩ := EdgeRow.exists_sign (by norm_num) hi ho
  have LK : L ≠ K := hi.ne (show (1 : Fin 4) ≠ 0 by decide)
  have NK : N ≠ K := hi.ne (show (2 : Fin 4) ≠ 0 by decide)
  have MK : M ≠ K := hi.ne (show (3 : Fin 4) ≠ 0 by decide)
  have NL : N ≠ L := hi.ne (show (2 : Fin 4) ≠ 1 by decide)
  have ML : M ≠ L := hi.ne (show (3 : Fin 4) ≠ 1 by decide)
  have MN : M ≠ N := hi.ne (show (3 : Fin 4) ≠ 2 by decide)
  have a1 : 0 < σ * det3 (x L - x K) (x N - x K) u := hσ 0 N NK NL
  have a2 : 0 < σ * det3 (x L - x K) (x M - x K) u := hσ 0 M MK ML
  have a3 : 0 < σ * det3 (x N - x L) (x M - x L) u := hσ 1 M ML MN
  -- the axis `e`
  obtain ⟨w, hw⟩ : ∃ w, w = x N - x K := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = ⟪w, u⟫ := ⟨_, rfl⟩
  have v0 : w - g • u ≠ 0 := by
    intro h
    rw [← hw, sub_eq_zero.1 h] at a1
    have : det3 (x L - x K) (g • u) u = 0 := by simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, mul_zero] at a1; exact lt_irrefl _ a1
  obtain ⟨b, b0, ee⟩ := exists_unit v0
  obtain ⟨e, he⟩ : ∃ e, e = b • (w - g • u) := ⟨_, rfl⟩
  rw [← he] at ee
  have eu : ⟪e, u⟫ = 0 := by rw [he, real_inner_smul_left, inner_sub_left, real_inner_smul_left, uu, ← hg]; ring
  have ue : ⟪u, e⟫ = 0 := by rw [real_inner_comm]; exact eu
  have hew : ∀ z, ⟪e, z⟫ = b * (⟪w, z⟫ - g * ⟪u, z⟫) := fun z => by rw [he, real_inner_smul_left, inner_sub_left, real_inner_smul_left]
  have ew : 0 < ⟪e, w⟫ := by
    have : b * ⟪e, w⟫ = 1 := by
      rw [← ee]; nth_rewrite 3 [he]
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, eu]; ring
    exact pos_of_mul_pos_right (this ▸ one_pos) b0.le
  have eLM : ⟪e, x L - x M⟫ = 0 := by
    rw [hew, real_inner_comm (x L - x M) w, real_inner_comm (x L - x M) u, hw, h1, ← hw, ← hg]; ring
  -- the axis `n`
  obtain ⟨n, hn⟩ : ∃ n, n = cross e u := ⟨_, rfl⟩
  have nz : ∀ z, ⟪n, z⟫ = det3 z e u := fun z => by rw [hn, inner_cross]
  have nu : ⟪n, u⟫ = 0 := by rw [nz]; simp only [det3]; ring
  have ne : ⟪n, e⟫ = 0 := by rw [nz]; simp only [det3]; ring
  have nn : ⟪n, n⟫ = 1 := by rw [hn, AnglesOfABipyramid.cross_inner, ee, uu, eu]; ring
  have dw : ∀ z, det3 z e u = b * det3 z w u := fun z => by rw [he]; simp only [det3, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have nw : ⟪n, w⟫ = 0 := by rw [nz, dw]; simp only [det3]; ring
  have nLM : ⟪n, (x L - x K) + (x M - x K)⟫ = 0 := by rw [nz, dw, hw, h2, mul_zero]
  have fr := area_frame eu ee
  rw [← hn] at fr
  -- the corners on the screen
  obtain ⟨p, hp⟩ : ∃ p, p = ⟪n, x L - x K⟫ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ⟪e, x L - x K⟫ := ⟨_, rfl⟩
  have pM : ⟪n, x M - x K⟫ = -p := by rw [inner_add_right] at nLM; linarith
  have yM : ⟪e, x M - x K⟫ = y := by
    have : ⟪e, x L - x M⟫ = ⟪e, x L - x K⟫ - ⟪e, x M - x K⟫ := by rw [← inner_sub_right]; congr 1; abel
    linarith
  have b1 : 0 < (σ * p) * ⟪e, w⟫ := by
    have := fr (x L - x K) (x N - x K)
    rw [← hw, nw, ← hp] at this; rw [← hw] at a1
    have : det3 (x L - x K) w u = p * ⟪e, w⟫ := by linarith
    rw [this] at a1; linarith
  have b2 : 0 < (σ * p) * (2 * y) := by
    have := fr (x L - x K) (x M - x K)
    rw [pM, yM, ← hp, ← hy] at this
    have : det3 (x L - x K) (x M - x K) u = p * (2 * y) := by linarith
    rw [this] at a2; linarith
  have b3 : 0 < (σ * p) * (2 * (⟪e, w⟫ - y)) := by
    have := fr (x N - x L) (x M - x L)
    have e1 : x N - x L = w - (x L - x K) := by rw [hw]; abel
    have e2 : x M - x L = (x M - x K) - (x L - x K) := by abel
    rw [e1, e2] at this a3
    simp only [inner_sub_right _ w, inner_sub_right _ (x M - x K), pM, yM, ← hp, ← hy, nw] at this
    have : det3 (w - (x L - x K)) (x M - x K - (x L - x K)) u = p * (2 * (⟪e, w⟫ - y)) := by linarith
    rw [this] at a3; linarith
  have sp : 0 < σ * p := pos_of_mul_pos_left b1 ew.le
  have y0 : 0 < y := by linarith [pos_of_mul_pos_right b2 sp.le]
  have y1 : y < ⟪e, w⟫ := by linarith [pos_of_mul_pos_right b3 sp.le]
  have p0 : p ≠ 0 := by rintro rfl; simp at sp
  have nLM' : ⟪n, x L - x M⟫ = 2 * p := by
    have : ⟪n, x L - x M⟫ = ⟪n, x L - x K⟫ - ⟪n, x M - x K⟫ := by rw [← inner_sub_right]; congr 1; abel
    linarith
  have d0 : ⟪u, x L - x M⟫ ≠ 0 := by rw [inner_sub_right]; exact sub_ne_zero.2 h3
  have y0' : ⟪e, x K⟫ < ⟪e, x L⟫ := by rw [inner_sub_right] at hy; linarith
  have y1' : ⟪e, x L⟫ < ⟪e, x N⟫ := by rw [hw, inner_sub_right] at y1; rw [inner_sub_right] at hy; linarith
  have eML : ⟪e, x M⟫ = ⟪e, x L⟫ := by rw [inner_sub_right] at eLM; linarith
  -- the sign of `n`
  obtain ⟨τ, τ1, τ2⟩ : ∃ τ : ℝ, τ * τ = 1 ∧ 0 < (τ * ⟪n, x L - x M⟫) * ⟪u, x L - x M⟫ := by
    have : ⟪n, x L - x M⟫ * ⟪u, x L - x M⟫ ≠ 0 := mul_ne_zero (by rw [nLM']; exact mul_ne_zero two_ne_zero p0) d0
    rcases lt_or_gt_of_ne this with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  have τ0 : τ ≠ 0 := by rintro rfl; simp at τ1
  refine isRupert_of_pairs (k := K) (m := N) (i₀ := L) (j₀ := M) (n := τ • n) uu ee (by rw [real_inner_smul_left, real_inner_smul_right, nn, mul_one, τ1]) eu (by rw [real_inner_smul_left, nu, mul_zero])
    (by rw [real_inner_smul_left, ne, mul_zero]) (by rw [real_inner_smul_left, ← hw, nw, mul_zero]) (fun j jK jN => ?_) (by rw [real_inner_smul_left, nLM, mul_zero]) eLM y0' y1'
    (by rw [real_inner_smul_left, nLM']; exact mul_ne_zero τ0 (mul_ne_zero two_ne_zero p0))
  by_cases jL : j = L
  · subst jL
    exact .inr ⟨M, by rw [real_inner_smul_left, nLM, mul_zero], eLM, y0', y1', by rw [real_inner_smul_left]; exact τ2⟩
  by_cases jM : j = M
  · subst jM
    refine .inr ⟨L, by rw [real_inner_smul_left, add_comm, nLM, mul_zero], ?_, by rw [eML]; exact y0', by rw [eML]; exact y1', ?_⟩
    · rw [inner_sub_right, eML, sub_self]
    · rw [← neg_sub (x L) (x j), inner_neg_right, inner_neg_right, neg_mul_neg, real_inner_smul_left]; exact τ2
  refine .inl (quad_inside (κ := τ) (fun p q => ?_) τ0 hσ jK jL jN jM)
  rw [real_inner_smul_left, real_inner_smul_left]
  have := fr p q
  rw [one_mul] at this
  rw [← this]; ring

end KiteShadow

open KiteShadow

theorem shadowWithAMirrorLineIsRupert : ShadowWithAMirrorLineIsRupert := by
  intro V K N u e n hK hN n0 eu nu ne nN hp h
  obtain ⟨p, pV, pK, pN, hno⟩ := exists_outer hK n0 nu nN hp
  obtain ⟨q, qV, q1, q2, q3, q4, q5⟩ := (h p pV pK pN).resolve_left hno
  have u0 : u ≠ 0 := by rintro rfl; simp at q5
  have e0 : e ≠ 0 := by rintro rfl; simp at q3
  obtain ⟨a, a0, uu⟩ := exists_unit u0
  obtain ⟨b, b0, ee⟩ := exists_unit e0
  obtain ⟨c, c0, nn⟩ := exists_unit n0
  have := isRupert_of_pairs (x := fun i : V => (i : ℝ³)) (k := ⟨K, hK⟩) (m := ⟨N, hN⟩) (i₀ := ⟨p, pV⟩) (j₀ := ⟨q, qV⟩) uu ee nn
    (by rw [real_inner_smul_left, real_inner_smul_right, eu, mul_zero, mul_zero]) (by rw [real_inner_smul_left, real_inner_smul_right, nu, mul_zero, mul_zero])
    (by rw [real_inner_smul_left, real_inner_smul_right, ne, mul_zero, mul_zero]) (by rw [real_inner_smul_left, nN, mul_zero]) ?_
    (by rw [real_inner_smul_left, q1, mul_zero]) (by rw [real_inner_smul_left, q2, mul_zero])
    (by rw [real_inner_smul_left, real_inner_smul_left]; exact mul_lt_mul_of_pos_left q3 b0) (by rw [real_inner_smul_left, real_inner_smul_left]; exact mul_lt_mul_of_pos_left q4 b0)
    (by rw [real_inner_smul_left]; exact mul_ne_zero c0.ne' (left_ne_zero_of_mul q5.ne'))
  · convert this using 1
    ext z; simp
  · rintro ⟨i, iV⟩ ik im
    rcases h i iV (fun e => ik (Subtype.ext e)) (fun e => im (Subtype.ext e)) with ⟨t, ht⟩ | ⟨j, jV, h1, h2, h3, h4, h5⟩
    · left
      refine pic_inside (u := u) ee nn (by rw [real_inner_smul_left, eu, mul_zero]) (by rw [real_inner_smul_left, nu, mul_zero])
        (by rw [real_inner_smul_left, real_inner_smul_right, ne, mul_zero, mul_zero]) ⟨t, ht⟩
    · refine .inr ⟨⟨j, jV⟩, by rw [real_inner_smul_left, h1, mul_zero], by rw [real_inner_smul_left, h2, mul_zero],
        by rw [real_inner_smul_left, real_inner_smul_left]; exact mul_lt_mul_of_pos_left h3 b0, by rw [real_inner_smul_left, real_inner_smul_left]; exact mul_lt_mul_of_pos_left h4 b0, ?_⟩
      rw [real_inner_smul_left, real_inner_smul_left]
      have := mul_pos (mul_pos c0 a0) h5
      linarith

theorem kiteShadowIsRupert : KiteShadowIsRupert := by
  intro m x u K L N M hi ho h1 h2 h3
  obtain ⟨c, c0, uu⟩ := exists_unit ho.1
  refine isRupert_of_kite uu hi ⟨smul_ne_zero c0.ne' ho.1, fun i => ?_⟩ ?_ ?_ ?_
  · obtain ⟨m, k1, k2, k3⟩ := ho.2 i
    exact ⟨m, by rw [real_inner_smul_right, k1, mul_zero], k2, k3⟩
  · rw [real_inner_smul_left, real_inner_smul_right] at uu
    rw [real_inner_smul_right, real_inner_smul_right]
    linear_combination c * c * h1 - ⟪x L - x M, x N - x K⟫ * uu
  · have : ∀ a b : ℝ³, det3 a b (c • u) = c * det3 a b u := fun a b => by simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, h2, mul_zero]
  · rw [real_inner_smul_left, real_inner_smul_left]
    exact fun h => h3 (mul_left_cancel₀ c0.ne' h)

namespace KiteShadow

/-! ### An example -/

/-- A solid with 7 vertices. Seen along the third axis, the first four points are a kite with the axis from `(0, 0)` to `(0, 11)`, and the other three are inside. The depths of the side corners are `2` and `3`. This is the only difference to a solid with the mirror plane `x = 0`.
If both depths were `2`, then the solid would be symmetric, and the theorem would say nothing about this view. -/
noncomputable def ex : Fin 7 → ℝ³ := ![!₂[0, 0, -3], !₂[-6, 7, 2], !₂[0, 11, -3], !₂[6, 7, 3], !₂[5, 7, -3], !₂[-5, 7, -3], !₂[0, 1, 3]]

theorem ex_outline : HasOutline ex !₂[0, 0, 1] ![0, 1, 2, 3] := by
  refine ⟨fun h => ?_, fun i => ⟨(![!₂[-7, -6, 0], !₂[-2, 3, 0], !₂[2, 3, 0], !₂[7, -6, 0]] : Fin 4 → ℝ³) i, ?_, ?_, fun j => ?_⟩⟩
  · have := congrArg (fun v : ℝ³ => v 2) h
    simp at this
  · fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three]
  · fin_cases i <;> simp [ex, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp [ex, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem ex_isRupert : IsRupert (univ.image ex) := by
  refine kiteShadowIsRupert 7 ex !₂[0, 0, 1] 0 1 2 3 (by decide) ex_outline ?_ ?_ ?_
  · simp [ex, PiLp.inner_apply, Fin.sum_univ_three]
  · simp [ex, det3]
  · simp [ex, PiLp.inner_apply, Fin.sum_univ_three]

end KiteShadow

namespace KiteShadow

/-! ### The parallelogram -/

open SameShadow (sc sc_comb sc_add_right sc_sub_right sc_comm side_eq det3_corner exists_halfTurn isRupert_of_corners exists_solution)

/-- A point is over an inner point of a solid if its projection is an inner point of the shadow. -/
theorem exists_over {S : Set ℝ³} (hS : Convex ℝ S) (h0 : (interior S).Nonempty) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {P : ℝ³ →L[ℝ] F} (hP : Function.Surjective P) {y : F}
    (hy : y ∈ interior (P '' S)) : ∃ s ∈ interior S, P s = y := by
  have ho : IsOpen (P '' interior S) := P.isOpenMap hP _ isOpen_interior
  have hc : Convex ℝ (P '' interior S) := hS.interior.linear_image (P : ℝ³ →ₗ[ℝ] F)
  have sub : P '' S ⊆ closure (P '' interior S) := by
    refine subset_trans (Set.image_mono ?_) (image_closure_subset_closure_image P.continuous)
    rw [hS.closure_interior_eq_closure_of_nonempty_interior h0]
    exact subset_closure
  have h1 := interior_mono sub hy
  rw [hc.interior_closure_eq_interior_of_nonempty_interior (by rw [ho.interior_eq]; exact h0.image _), ho.interior_eq] at h1
  exact h1

/-- If the points on the boundary of the shadow are exchanged by the half-turn `v ↦ m - v`, then the half-turn of an inner point is inside. -/
theorem half_turn_inside {V : Finset ℝ³} {u m : ℝ³} (h : ∀ v ∈ V, (∃ t : ℝ, v + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) ∨ ∃ q ∈ V, ∃ t : ℝ, q = m - v + t • u) {v : ℝ³}
    (hv : ∃ t : ℝ, v + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) : ∃ t : ℝ, m - v + t • u ∈ interior (convexHull ℝ (V : Set ℝ³)) := by
  let P : ℝ³ →L[ℝ] (ℝ ∙ u)ᗮ := (ℝ ∙ u)ᗮ.orthogonalProjectionOnto
  have hP : Function.Surjective P := fun y => ⟨y, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  have Pu : P u = 0 := Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (Submodule.mem_span_singleton_self u)
  have Pt : ∀ (a : ℝ³) (t : ℝ), P (a + t • u) = P a := fun a t => by rw [map_add, map_smul, Pu, smul_zero, add_zero]
  have img : P '' convexHull ℝ (V : Set ℝ³) = convexHull ℝ (Set.range fun q : V => P q) := by
    have := LinearMap.image_convexHull (P : ℝ³ →ₗ[ℝ] (ℝ ∙ u)ᗮ) (V : Set ℝ³)
    refine this.trans (congrArg _ ?_)
    ext z; simp
  have down : ∀ a : ℝ³, (∃ t : ℝ, a + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) → P a ∈ interior (convexHull ℝ (Set.range fun q : V => P q)) := by
    rintro a ⟨t, ht⟩
    rw [← img, ← Pt a t]
    exact interior_maximal (Set.image_mono interior_subset) (P.isOpenMap hP _ isOpen_interior) ⟨_, ht, rfl⟩
  let f : (ℝ ∙ u)ᗮ →ᵃ[ℝ] (ℝ ∙ u)ᗮ := AffineMap.const ℝ _ (P m) - AffineMap.id ℝ _
  have fe : ∀ z, f z = P m - z := fun z => rfl
  have h1 := symmetric_inside (f := f) (by change Continuous fun z => P m - z; fun_prop) (fun z => by rw [fe, fe, sub_sub_cancel]) (z := fun q : V => P q) (fun i => ?_) (down v hv)
  · rw [fe, ← map_sub, ← img] at h1
    obtain ⟨t0, ht0⟩ := hv
    obtain ⟨s, hs, e⟩ := exists_over (convex_convexHull ℝ _) ⟨_, ht0⟩ hP h1
    have k : P (s - (m - v)) = 0 := by rw [map_sub, e, sub_self]
    have k2 : s - (m - v) ∈ (ℝ ∙ u)ᗮᗮ := Submodule.orthogonalProjectionOnto_eq_zero_iff.1 k
    rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at k2
    obtain ⟨t, ht⟩ := k2
    exact ⟨t, by rw [ht, add_sub_cancel]; exact hs⟩
  · rcases h i i.2 with h | ⟨q, hq, t, e⟩
    · exact .inl (down _ h)
    · exact .inr ⟨⟨q, hq⟩, by rw [fe, ← map_sub]; change P q = _; rw [e, Pt]⟩

/-- The parallelogram, with an explicit solution of the inequalities. The corners `x`, `z`, `y`, `w` turn counterclockwise. -/
theorem isRupert_of_half_turn {V : Finset ℝ³} {x y z w u : ℝ³} {c : ℝ} (hu : x + y - (z + w) = c • u) (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (hw : w ∈ V) (hD : 0 < Minimality.det3 (x - y) (z - w) u)
    (hV : ∀ v ∈ V, v ≠ x → v ≠ y → v ≠ z → v ≠ w → ∃ t : ℝ, v + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) {r α β : ℝ}
    (h1 : 0 < r * (sc u (x - y) (x - y) + sc u (x - y) (z - w)) + ⟪x - y, u⟫ * β)
    (h2 : 0 < r * (sc u (x - y) (z - w) - sc u (x - y) (x - y)) + ⟪x - y, u⟫ * α)
    (h3 : 0 < r * (sc u (z - w) (z - w) - sc u (x - y) (z - w)) + ⟪z - w, u⟫ * α)
    (h4 : r * (sc u (x - y) (z - w) + sc u (z - w) (z - w)) + ⟪z - w, u⟫ * β < 0) : IsRupert V := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [Minimality.det3, Minimality.cross] at hD
  have hU : ⟪u, u⟫ ≠ 0 := inner_self_ne_zero.mpr hu0
  obtain ⟨L, hL, hLv⟩ := exists_halfTurn hu0
  have sum : x + y = z + w + c • u := by rw [← hu]; abel
  have half : (c / 2) • u = (1 / 2 : ℝ) • (x + y - (z + w)) := by rw [hu, smul_smul]; congr 1; ring
  have half' : (-(c / 2)) • u = -((1 / 2 : ℝ) • (x + y - (z + w))) := by rw [neg_smul, half]
  have hUe : c * ⟪u, u⟫ = ⟪x, u⟫ + ⟪y, u⟫ - (⟪z, u⟫ + ⟪w, u⟫) := by
    rw [← real_inner_smul_left, ← hu, inner_sub_left, inner_add_left, inner_add_left]
  have s1 : x - w = ((1 : ℝ) / 2) • (x - y) + ((1 : ℝ) / 2) • (z - w) + (c / 2) • u := by rw [half]; module
  have s2 : z - x = ((-1 : ℝ) / 2) • (x - y) + ((1 : ℝ) / 2) • (z - w) + (-(c / 2)) • u := by rw [half']; module
  have s3 : y - z = ((-1 : ℝ) / 2) • (x - y) + ((-1 : ℝ) / 2) • (z - w) + (c / 2) • u := by rw [half]; module
  have s4 : w - y = ((1 : ℝ) / 2) • (x - y) + ((-1 : ℝ) / 2) • (z - w) + (-(c / 2)) • u := by rw [half']; module
  have qx : ∀ δ : ℝ, x + δ • u - (1 / 2 : ℝ) • (x + y) = ((1 : ℝ) / 2) • (x - y) + ((0 : ℝ) / 2) • (z - w) + δ • u := fun δ => by module
  have qy : ∀ δ : ℝ, y + δ • u - (1 / 2 : ℝ) • (x + y) = ((-1 : ℝ) / 2) • (x - y) + ((0 : ℝ) / 2) • (z - w) + δ • u := fun δ => by module
  have qz : ∀ δ : ℝ, z + δ • u - (1 / 2 : ℝ) • (x + y) = ((0 : ℝ) / 2) • (x - y) + ((1 : ℝ) / 2) • (z - w) + (δ - c / 2) • u := fun δ => by rw [sum]; module
  have qw : ∀ δ : ℝ, w + δ • u - (1 / 2 : ℝ) • (x + y) = ((0 : ℝ) / 2) • (x - y) + ((-1 : ℝ) / 2) • (z - w) + (δ - c / 2) • u := fun δ => by rw [sum]; module
  have hd : ⟪x - y, u⟫ = ⟪x, u⟫ - ⟪y, u⟫ := inner_sub_left _ _ _
  have he : ⟪z - w, u⟫ = ⟪z, u⟫ - ⟪w, u⟫ := inner_sub_left _ _ _
  refine isRupert_of_corners hL (x + y - (⟪x + y, u⟫ / ⟪u, u⟫) • u) ((2 * r) • u) (-Minimality.cross ((2 * r) • u) ((1 / 2 : ℝ) • (x + y)))
    ((-⟪u, u⟫ * (α + β) / (2 * Minimality.det3 (x - y) (z - w) u)) • (x - y) + (⟪u, u⟫ * (β - α) / (2 * Minimality.det3 (x - y) (z - w) u)) • (z - w)) hu0 fun v hv => ?_
  by_cases vx : v = x
  · refine Or.inr ⟨z, hz, y, hy, w, hw, ⟪x - y, u⟫ / ⟪u, u⟫, ?_, ?_, ?_, ?_⟩
    · rw [hLv, vx, hd, inner_add_left]
      match_scalars <;> field_simp <;> ring
    · rw [s3, s4, det3_corner]; linarith
    · rw [side_eq rfl hD.ne' s3 (qy _), div_mul_cancel₀ _ hU]; linarith
    · rw [side_eq rfl hD.ne' s4 (qy _), div_mul_cancel₀ _ hU]; linarith
  by_cases vy : v = y
  · refine Or.inr ⟨w, hw, x, hx, z, hz, -⟪x - y, u⟫ / ⟪u, u⟫, ?_, ?_, ?_, ?_⟩
    · rw [hLv, vy, hd, inner_add_left]
      match_scalars <;> field_simp <;> ring
    · rw [s1, s2, det3_corner]; linarith
    · rw [side_eq rfl hD.ne' s1 (qx _), div_mul_cancel₀ _ hU]; linarith
    · rw [side_eq rfl hD.ne' s2 (qx _), div_mul_cancel₀ _ hU]; linarith
  by_cases vz : v = z
  · refine Or.inr ⟨y, hy, w, hw, x, hx, ⟪z - w, u⟫ / ⟪u, u⟫, ?_, ?_, ?_, ?_⟩
    · have e : (2 * ⟪z, u⟫ / ⟪u, u⟫) • u - z + (x + y - (⟪x + y, u⟫ / ⟪u, u⟫) • u) = w + (2 * ⟪z, u⟫ / ⟪u, u⟫ - ⟪x + y, u⟫ / ⟪u, u⟫ + c) • u := by
        generalize ⟪x + y, u⟫ / ⟪u, u⟫ = k
        rw [sum]; module
      rw [hLv, vz, e]
      congr 2
      rw [he, inner_add_left]
      field_simp
      linarith
    · rw [s4, s1, det3_corner]; linarith
    · rw [side_eq rfl hD.ne' s4 (qw _), div_mul_cancel₀ _ hU]; linarith
    · rw [side_eq rfl hD.ne' s1 (qw _), div_mul_cancel₀ _ hU]; linarith
  by_cases vw : v = w
  · refine Or.inr ⟨x, hx, z, hz, y, hy, -⟪z - w, u⟫ / ⟪u, u⟫, ?_, ?_, ?_, ?_⟩
    · have e : (2 * ⟪w, u⟫ / ⟪u, u⟫) • u - w + (x + y - (⟪x + y, u⟫ / ⟪u, u⟫) • u) = z + (2 * ⟪w, u⟫ / ⟪u, u⟫ - ⟪x + y, u⟫ / ⟪u, u⟫ + c) • u := by
        generalize ⟪x + y, u⟫ / ⟪u, u⟫ = k
        rw [sum]; module
      rw [hLv, vw, e]
      congr 2
      rw [he, inner_add_left]
      field_simp
      linarith
    · rw [s2, s3, det3_corner]; linarith
    · rw [side_eq rfl hD.ne' s2 (qz _), div_mul_cancel₀ _ hU]; linarith
    · rw [side_eq rfl hD.ne' s3 (qz _), div_mul_cancel₀ _ hU]; linarith
  · obtain ⟨t, ht⟩ := half_turn_inside (m := x + y) (fun q hq => by
      by_cases qx : q = x
      · exact .inr ⟨y, hy, 0, by rw [qx]; module⟩
      by_cases qy : q = y
      · exact .inr ⟨x, hx, 0, by rw [qy]; module⟩
      by_cases qz : q = z
      · exact .inr ⟨w, hw, -c, by rw [qz, sum]; module⟩
      by_cases qw : q = w
      · exact .inr ⟨z, hz, -c, by rw [qw, sum]; module⟩
      exact .inl (hV q hq qx qy qz qw)) (hV v hv vx vy vz vw)
    refine .inl ⟨t - 2 * ⟪v, u⟫ / ⟪u, u⟫ + ⟪x + y, u⟫ / ⟪u, u⟫, ?_⟩
    convert ht using 1
    rw [hLv]; module

/-- The four numbers give a solution. -/
theorem isRupert_of_numbers {V : Finset ℝ³} {x y z w u : ℝ³} {c : ℝ} (hu : x + y - (z + w) = c • u) (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (hw : w ∈ V) (hD : 0 < Minimality.det3 (x - y) (z - w) u)
    (hV : ∀ v ∈ V, v ≠ x → v ≠ y → v ≠ z → v ≠ w → ∃ t : ℝ, v + t • u ∈ interior (convexHull ℝ (V : Set ℝ³))) {d e k l : ℝ} (hd : d = ⟪x - y, u⟫) (he : e = ⟪z - w, u⟫)
    (hk : k = ⟪e • (x - y) - d • (z - w), (z - w) - (x - y)⟫) (hl : l = ⟪e • (x - y) - d • (z - w), (x - y) + (z - w)⟫)
    (hp : 0 < e * k ∨ 0 < -(e * l) ∨ 0 < d * k ∨ 0 < d * l) (hn : e * k < 0 ∨ -(e * l) < 0 ∨ d * k < 0 ∨ d * l < 0) : IsRupert V := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [Minimality.det3, Minimality.cross] at hD
  have U := real_inner_self_pos.2 hu0
  have c1 := sc_comb u (x - y) (z - w) (x - y + (z - w))
  have c2 := sc_comb u (x - y) (z - w) (z - w - (x - y))
  rw [sc_add_right, sc_add_right, sc_comm u (z - w) (x - y), ← hd, ← he] at c1
  rw [sc_sub_right u (x - y) (z - w) (x - y), sc_sub_right u (z - w) (z - w) (x - y), sc_comm u (z - w) (x - y), ← hd, ← he] at c2
  have c1' : e * (sc u (x - y) (x - y) + sc u (x - y) (z - w)) - d * (sc u (x - y) (z - w) + sc u (z - w) (z - w)) = ⟪u, u⟫ * l := by
    rw [c1, hl, inner_sub_left (e • (x - y)), real_inner_smul_left, real_inner_smul_left]
  have c2' : e * (sc u (x - y) (z - w) - sc u (x - y) (x - y)) - d * (sc u (z - w) (z - w) - sc u (x - y) (z - w)) = ⟪u, u⟫ * k := by
    rw [c2, hk, inner_sub_left (e • (x - y)), real_inner_smul_left, real_inner_smul_left]
  -- two numbers with the same sign
  have same : ∀ {a b m : ℝ}, 0 < a * b → 0 < a * m → 0 < b * m := fun {a b m} h h' => by
    have : 0 < a ^ 2 * (b * m) := by linarith [mul_pos h h']
    exact pos_of_mul_pos_right this (sq_nonneg a)
  obtain ⟨r, α, β, h1, h2, h3, h4⟩ : ∃ r α β : ℝ, 0 < r * (sc u (x - y) (x - y) + sc u (x - y) (z - w)) + d * β ∧ 0 < r * (sc u (x - y) (z - w) - sc u (x - y) (x - y)) + d * α ∧
      0 < r * (sc u (z - w) (z - w) - sc u (x - y) (z - w)) + e * α ∧ r * (sc u (x - y) (z - w) + sc u (z - w) (z - w)) + e * β < 0 := by
    refine exists_solution ?_ ?_ ?_ ?_
    · intro h h0
      rw [c1'] at h0
      have l0 := (mul_eq_zero.1 h0).resolve_left U.ne'
      rw [l0, mul_zero, mul_zero, neg_zero] at hp hn
      simp only [lt_irrefl, false_or, or_false] at hp hn
      have h' : 0 < e * d := by linarith
      rcases hp with hp | hp <;> rcases hn with hn | hn
      · linarith
      · linarith [same h' hp]
      · linarith [same h hp]
      · linarith
    · intro h h0
      rw [c2'] at h0
      have k0 := (mul_eq_zero.1 h0).resolve_left U.ne'
      rw [k0, mul_zero, mul_zero] at hp hn
      simp only [lt_irrefl, false_or] at hp hn
      have h' : 0 < -e * d := by linarith
      have h'' : 0 < d * -e := by linarith
      rcases hp with hp | hp <;> rcases hn with hn | hn
      · linarith
      · linarith [same h' (show 0 < -e * l by linarith)]
      · linarith [same h'' hp]
      · linarith
    · intro h
      rw [h] at c1' c2' hp hn
      simp only [zero_mul, lt_irrefl, or_false, sub_zero] at c1' c2' hp hn
      have m : 0 < (e * k) * (e * l) := by
        rcases hp with hp | hp <;> rcases hn with hn | hn
        · linarith
        · exact mul_pos hp (by linarith)
        · exact mul_pos_of_neg_of_neg hn (by linarith)
        · linarith
      have e0 : e ≠ 0 := by rintro rfl; simp at m
      refine ⟨e0, pos_of_mul_pos_right (a := e ^ 4) ?_ (by positivity)⟩
      have : e ^ 4 * ((sc u (x - y) (x - y) + sc u (x - y) (z - w)) * (sc u (x - y) (z - w) - sc u (x - y) (x - y))) = ⟪u, u⟫ ^ 2 * ((e * k) * (e * l)) := by
        linear_combination e ^ 2 * (e * (sc u (x - y) (z - w) - sc u (x - y) (x - y))) * c1' + e ^ 2 * (⟪u, u⟫ * l) * c2'
      rw [this]; positivity
    · intro h
      rw [h] at c1' c2' hp hn
      simp only [zero_mul, neg_zero, lt_irrefl, false_or, zero_sub] at c1' c2' hp hn
      have m : 0 < -((d * k) * (d * l)) := by
        rcases hp with hp | hp <;> rcases hn with hn | hn
        · linarith
        · linarith [mul_neg_of_pos_of_neg hp hn]
        · linarith [mul_neg_of_neg_of_pos hn hp]
        · linarith
      have d0 : d ≠ 0 := by rintro rfl; simp at m
      refine ⟨d0, pos_of_mul_pos_right (a := d ^ 4) ?_ (by positivity)⟩
      have : d ^ 4 * ((-(sc u (x - y) (z - w) + sc u (z - w) (z - w))) * (sc u (z - w) (z - w) - sc u (x - y) (z - w))) = ⟪u, u⟫ ^ 2 * (-((d * k) * (d * l))) := by
        linear_combination d ^ 2 * (d * (sc u (z - w) (z - w) - sc u (x - y) (z - w))) * c1' - d ^ 2 * (⟪u, u⟫ * l) * c2'
      rw [this]; positivity
  rw [hd] at h1 h2; rw [he] at h3 h4
  exact isRupert_of_half_turn hu hx hy hz hw hD hV h1 h2 h3 h4

theorem det3_eq (a b c : ℝ³) : Minimality.det3 a b c = det3 a b c := by simp [Minimality.det3, Minimality.cross, det3, PiLp.inner_apply, Fin.sum_univ_three]; ring

end KiteShadow

theorem parallelogramShadowWithTwoSignsIsRupert : ParallelogramShadowWithTwoSignsIsRupert := by
  intro V x y z w u c hx hy hz hw hu hD hV P Q d e H f hp hn
  have hd : d = ⟪x - y, u⟫ := real_inner_comm _ _
  have he : e = ⟪z - w, u⟫ := real_inner_comm _ _
  have hp' : 0 < e * ⟪H, Q - P⟫ ∨ 0 < -(e * ⟪H, P + Q⟫) ∨ 0 < d * ⟪H, Q - P⟫ ∨ 0 < d * ⟪H, P + Q⟫ := by
    obtain ⟨i, hi⟩ := hp
    fin_cases i
    exacts [.inl hi, .inr (.inl hi), .inr (.inr (.inl hi)), .inr (.inr (.inr hi))]
  have hn' : e * ⟪H, Q - P⟫ < 0 ∨ -(e * ⟪H, P + Q⟫) < 0 ∨ d * ⟪H, Q - P⟫ < 0 ∨ d * ⟪H, P + Q⟫ < 0 := by
    obtain ⟨i, hi⟩ := hn
    fin_cases i
    exacts [.inl hi, .inr (.inl hi), .inr (.inr (.inl hi)), .inr (.inr (.inr hi))]
  rcases lt_or_gt_of_ne hD with h | h
  · -- look from the other side
    have eH : (-e) • (x - y) - (-d) • (z - w) = -H := by simp only [H, P, Q]; module
    refine isRupert_of_numbers (u := -u) (c := -c) (d := -d) (e := -e) (k := -⟪H, Q - P⟫) (l := -⟪H, P + Q⟫) (by rw [hu]; module) hx hy hz hw ?_ (fun v hv h1 h2 h3 h4 => ?_)
      (by rw [inner_neg_right, hd]) (by rw [inner_neg_right, he]) (by rw [eH, inner_neg_left]) (by rw [eH, inner_neg_left]) (by simpa only [neg_mul_neg] using hp') (by simpa only [neg_mul_neg] using hn')
    · have : det3 (x - y) (z - w) (-u) = -det3 (x - y) (z - w) u := by simp only [det3, PiLp.neg_apply]; ring
      rw [det3_eq, this]; exact neg_pos.2 h
    · obtain ⟨t, ht⟩ := hV v hv h1 h2 h3 h4
      exact ⟨-t, by rwa [neg_smul_neg]⟩
  · exact isRupert_of_numbers hu hx hy hz hw (by rw [det3_eq]; exact h) hV hd he rfl rfl hp' hn'

namespace KiteShadow

/-! ### An example for the parallelogram -/

/-- The first four points are the corners of a parallelogram in one plane. Seen along the third axis, the other three points are inside. -/
noncomputable def ex2 : Finset ℝ³ := {!₂[4, 0, 0], !₂[-4, 0, 0], !₂[6, 4, 1], !₂[-6, -4, -1], !₂[2, 1, 5], !₂[1, 1, -5], !₂[3, 2, -6]}

theorem ex2_inside {v : ℝ³} {t a b c d : ℝ} (a0 : 0 < a) (b0 : 0 < b) (c0 : 0 < c) (d0 : 0 < d) (h : a + b + c + d = 1)
    (e : v + t • !₂[0, 0, 1] = a • !₂[4, 0, 0] + b • !₂[-4, 0, 0] + c • !₂[6, 4, 1] + d • !₂[2, 1, 5]) : ∃ t : ℝ, v + t • !₂[0, 0, 1] ∈ interior (convexHull ℝ (ex2 : Set ℝ³)) := by
  have hi : AffineIndependent ℝ ![(!₂[4, 0, 0] : ℝ³), !₂[-4, 0, 0], !₂[6, 4, 1], !₂[2, 1, 5]] := by
    apply Noperts.affineIndependent_of_det3_ne_zero
    simp [Noperts.det3, Matrix.det_fin_three]
    norm_num
  refine ⟨t, interior_mono (convexHull_mono ?_) ((SameShadow.mem_interior_tetra hi _).2 ⟨a, b, c, d, a0, b0, c0, d0, h, e⟩)⟩
  rintro p (rfl | rfl | rfl | rfl) <;> simp [ex2]

theorem ex2_isRupert : IsRupert ex2 := by
  refine parallelogramShadowWithTwoSignsIsRupert ex2 !₂[4, 0, 0] !₂[-4, 0, 0] !₂[6, 4, 1] !₂[-6, -4, -1] !₂[0, 0, 1] 0 (by simp [ex2]) (by simp [ex2]) (by simp [ex2]) (by simp [ex2]) ?_ ?_ ?_ ⟨0, ?_⟩ ⟨1, ?_⟩
  · ext i; fin_cases i <;> simp
  · simp [det3]
  · intro v hv h1 h2 h3 h4
    simp only [ex2, Finset.mem_insert, Finset.mem_singleton, h1, h2, h3, h4, false_or] at hv
    rcases hv with rfl | rfl | rfl
    · refine ex2_inside (t := -19 / 8) (a := 7 / 32) (b := 5 / 32) (c := 1 / 8) (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      ext i; fin_cases i <;> simp <;> norm_num
    · refine ex2_inside (t := 61 / 8) (a := 3 / 32) (b := 9 / 32) (c := 1 / 8) (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      ext i; fin_cases i <;> simp <;> norm_num
    · refine ex2_inside (t := 71 / 8) (a := 1 / 32) (b := 3 / 32) (c := 3 / 8) (d := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
      ext i; fin_cases i <;> simp <;> norm_num
  · simp [PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [PiLp.inner_apply, Fin.sum_univ_three]; norm_num

end KiteShadow

end MinimalityExtra
