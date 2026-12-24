module

public import MathlibSubset
public import MinimalityExtra
public import MinimalityExtra.PassageSymmetry
public import Minimality.Tilt

/-!
# Opening a symmetric solid by a small move of its vertices

Let `x : ι → ℝ³` be a finite family of points with a symmetry `g` (an orthogonal map with
`g x_i = x_{σ i}`) and `w` a view.  In the trivial passage "inner copy turned by `g`" every inner point
lies over an outer one.  Move the points to `x + ε d` and turn the inner copy a little more, by a
rotation with velocity `ω` and a translation with velocity `τ`.  To first order the inner point `i`
moves relative to the outer point `σ i` with the velocity

  `openVel g σ x d ω τ i = g d_i + ω × x_{σ i} + τ - d_{σ i}`.

`Opening` asks that for every `i` the outer point `σ i` lies in a triangle of outer points seen along
`w`, strictly to the left of each side, or on a side that ends at `σ i`, and then the velocity points
strictly to the left of that side.

* `eventually_isRupert_of_opening`: then `x + ε d` is Rupert for all small `ε > 0`, and this is uniform:
  it holds for all `(ε, x', d')` near `(0, x, d)` for which `x'` still has the symmetry `g`, `σ`.
* `exists_radius_of_openings`: a compact set of directions `d` has a common bound for `ε` and `x'`.
* `Opening.combo`, `Opening.add_symmetric`: for a fixed `g`, `w` the directions that open form a convex
  cone, and symmetric displacements can be added freely.
-/

@[expose] public section

namespace SymOpen
open Minimality
open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ## A passage from triangles -/

/-- `q` lies strictly left of the three sides of the triangle `a b c`, seen along `w`. -/
def InTri (w a b c q : ℝ³) : Prop :=
  0 < det3 (b - a) (c - a) w ∧ 0 < det3 (b - a) (q - a) w ∧ 0 < det3 (c - b) (q - b) w ∧
    0 < det3 (a - c) (q - c) w

/-- After an orthogonal map the inner shadow is also the shadow of a rotated copy. -/
theorem exists_rotation_same_shadow {R L : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ SO3)
    (hL : L ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ∃ R₁ ∈ SO3, ∀ q : ℝ³, proj_xy (R₁.toEuclideanLin q) =
      proj_xy (R.toEuclideanLin (L.toEuclideanLin q)) := by
  have hd := MinimalityExtra.orth_det hL
  refine ⟨Matrix.diagonal ![1, 1, L.det] * (R * L), Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨mul_mem (MinimalityExtra.diag_orth hd) (mul_mem hR.1 hL), ?_⟩, fun q => ?_⟩
  · have h1 : R.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2
    rw [Matrix.det_mul, Matrix.det_mul, MinimalityExtra.diag_det, h1]
    linarith
  · rw [MinimalityExtra.proj_diag, MinimalityExtra.tel_mul]

/-- If the image of every point under `q ↦ L q + t`, `L` orthogonal, is seen along `w` strictly inside
a triangle of the points, then the points are Rupert. -/
theorem isRupert_of_inTri {ι : Type*} [Fintype ι] [DecidableEq ℝ³] (p : ι → ℝ³)
    {L : Matrix (Fin 3) (Fin 3) ℝ} (hL : L ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (t : ℝ³) {w : ℝ³}
    (hw : w ≠ 0) (h : ∀ i, ∃ a b c, InTri w (p a) (p b) (p c) (L.toEuclideanLin (p i) + t)) :
    IsRupert (univ.image p) := by
  obtain ⟨R, hR, r, hr, hRw⟩ := exists_rotation_to_ez_pos w hw
  obtain ⟨R₁, hR₁, hR₁L⟩ := exists_rotation_same_shadow hR hL
  rw [isRupert_iff_shadows]
  refine ⟨R₁, hR₁, proj_xy (R.toEuclideanLin t), R, hR, ?_⟩
  set P : ℝ³ →ₗ[ℝ] ℝ² := projL ∘ₗ R.toEuclideanLin with hP
  have hPa : ∀ q, P q = proj_xy (R.toEuclideanLin q) := fun q => rfl
  set S := outerShadow R (convexHull ℝ ((univ.image p : Finset ℝ³) : Set ℝ³)) with hS
  have hSe : S = P '' convexHull ℝ ((univ.image p : Finset ℝ³) : Set ℝ³) := rfl
  have hSc : Convex ℝ S := by rw [hSe]; exact (convex_convexHull ℝ _).linear_image P
  have hmem : ∀ i, P (p i) ∈ S := fun i =>
    ⟨p i, subset_convexHull ℝ _ (by simp), rfl⟩
  have hpos : ∀ {a b : ℝ³}, 0 < det3 a b w → 0 < cross2 (P a) (P b) :=
    fun h => cross2_proj_rot_pos hR hr hRw h
  have key : ∀ i, P (L.toEuclideanLin (p i) + t) ∈ interior S := by
    intro i
    obtain ⟨a, b, c, h0, h1, h2, h3⟩ := h i
    have hm : P (L.toEuclideanLin (p i) + t) ∈
        interior (convexHull ℝ (Set.range (tri (P (p a)) (P (p b)) (P (p c))))) := by
      refine mem_interior_tri ?_ ?_ ?_ ?_ <;> rw [← map_sub, ← map_sub]
      exacts [hpos h0, hpos h1, hpos h2, hpos h3]
    refine interior_mono (convexHull_min ?_ hSc) hm
    rintro _ ⟨j, rfl⟩
    have hcase : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases hcase j with rfl | rfl | rfl
    exacts [hmem a, hmem b, hmem c]
  let f : ℝ³ →ᵃ[ℝ] ℝ² := (projL ∘ₗ R₁.toEuclideanLin).toAffineMap +
    AffineMap.const ℝ ℝ³ (proj_xy (R.toEuclideanLin t))
  have hf : ∀ q, f q = proj_xy (R.toEuclideanLin t) + proj_xy (R₁.toEuclideanLin q) := by
    intro q; rw [add_comm]; rfl
  have hsub : convexHull ℝ ((univ.image p : Finset ℝ³) : Set ℝ³) ⊆ f ⁻¹' interior S := by
    refine convexHull_min ?_ (hSc.interior.affine_preimage f)
    intro q hq
    obtain ⟨i, -, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hq)
    have := key i
    rw [map_add, hPa, hPa, ← hR₁L, add_comm] at this
    rw [Set.mem_preimage, hf]
    exact this
  rintro _ ⟨q, hq, rfl⟩
  have := hsub hq
  rwa [Set.mem_preimage, hf] at this

/-! ## A rotation near the identity -/

/-- The displacement of `z` under the Cayley rotation with velocity `ω`, divided by the time `ε`. -/
noncomputable def turn (ω : ℝ³) (ε : ℝ) (z : ℝ³) : ℝ³ :=
  (1 + ε ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) / 4)⁻¹ • (cross ω z + (ε / 2) • cross ω (cross ω z))

theorem turn_zero (ω z : ℝ³) : turn ω 0 z = cross ω z := by simp [turn]

theorem exists_turn (ω : ℝ³) (ε : ℝ) :
    ∃ C ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ z, C.toEuclideanLin z = z + ε • turn ω ε z := by
  have hd : 1 + ε ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) / 4 ≠ 0 := by positivity
  refine ⟨1 + (ε * (1 + ε ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) / 4)⁻¹) •
    (crossMatrix ω + (ε / 2) • (crossMatrix ω * crossMatrix ω)), ?_, fun z => ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [crossMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring
  · ext i
    fin_cases i <;>
      simp [crossMatrix, turn, cross, Matrix.toLpLin_apply, dotProduct,
        Fin.sum_univ_three] <;> ring

theorem continuous_cross' : Continuous fun p : ℝ³ × ℝ³ => cross p.1 p.2 := by
  simp only [cross]; fun_prop

theorem _root_.Continuous.cross3 {X : Type*} [TopologicalSpace X] {f g : X → ℝ³} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun z => cross (f z) (g z) :=
  continuous_cross'.comp (hf.prodMk hg)

theorem _root_.Continuous.det3 {X : Type*} [TopologicalSpace X] {f g h : X → ℝ³} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun z => det3 (f z) (g z) (h z) :=
  (hf.cross3 hg).inner hh

theorem _root_.Continuous.turn {X : Type*} [TopologicalSpace X] (ω : ℝ³) {e : X → ℝ} {f : X → ℝ³}
    (he : Continuous e) (hf : Continuous f) : Continuous fun z => turn ω (e z) (f z) := by
  have h1 : Continuous fun z => cross ω (f z) := continuous_const.cross3 hf
  have h0 : Continuous fun z => (1 + e z ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2) / 4)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun z => by positivity
  refine h0.smul ?_
  exact h1.add ((he.div_const 2).smul (continuous_const.cross3 h1))

/-! ## First-order openings -/

variable {ι : Type*}

/-- The velocity of the inner point `i` relative to the outer point `σ i` below it. -/
noncomputable def openVel (g : Matrix (Fin 3) (Fin 3) ℝ) (σ : ι → ι) (x d : ι → ℝ³) (ω τ : ℝ³)
    (i : ι) : ℝ³ :=
  g.toEuclideanLin (d i) + cross ω (x (σ i)) + τ - d (σ i)

/-- The point `x c`, moving with velocity `v`, gets strictly to the left of the side from `x a` to `x b`:
it is there already, or it is an end of the side and `v` points to the left. -/
def LeftOf (x : ι → ℝ³) (w v : ℝ³) (c a b : ι) : Prop :=
  0 < det3 (x b - x a) (x c - x a) w ∨ ((c = a ∨ c = b) ∧ 0 < det3 (x b - x a) v w)

/-- The motion `(ω, τ)` moves every inner point strictly into a triangle `T i` of outer points. -/
def Opening (g : Matrix (Fin 3) (Fin 3) ℝ) (σ : ι → ι) (w : ℝ³) (T : ι → Fin 3 → ι) (x d : ι → ℝ³)
    (ω τ : ℝ³) : Prop :=
  ∀ i, 0 < det3 (x (T i 1) - x (T i 0)) (x (T i 2) - x (T i 0)) w ∧
    LeftOf x w (openVel g σ x d ω τ i) (σ i) (T i 0) (T i 1) ∧
    LeftOf x w (openVel g σ x d ω τ i) (σ i) (T i 1) (T i 2) ∧
    LeftOf x w (openVel g σ x d ω τ i) (σ i) (T i 2) (T i 0)

section cone
variable {g : Matrix (Fin 3) (Fin 3) ℝ} {σ : ι → ι} {w : ℝ³} {T : ι → Fin 3 → ι} {x : ι → ℝ³}

theorem cross_smul_add_smul_left (ω ω' z : ℝ³) (α β : ℝ) :
    cross (α • ω + β • ω') z = α • cross ω z + β • cross ω' z := by
  ext i; fin_cases i <;> simp [cross] <;> ring

theorem det3_smul_add_smul_mid (a u v w : ℝ³) (α β : ℝ) :
    det3 a (α • u + β • v) w = α * det3 a u w + β * det3 a v w := by
  simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem openVel_comb (d d' : ι → ℝ³) (ω ω' τ τ' : ℝ³) (α β : ℝ) (i : ι) :
    openVel g σ x (α • d + β • d') (α • ω + β • ω') (α • τ + β • τ') i =
      α • openVel g σ x d ω τ i + β • openVel g σ x d' ω' τ' i := by
  simp only [openVel, cross_smul_add_smul_left, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
  module

theorem LeftOf.combo {v v' : ℝ³} {c a b : ι} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : 0 < α + β)
    (h1 : LeftOf x w v c a b) (h2 : LeftOf x w v' c a b) : LeftOf x w (α • v + β • v') c a b := by
  rcases h1 with h1 | ⟨hc, h1⟩
  · exact Or.inl h1
  rcases h2 with h2 | ⟨-, h2⟩
  · exact Or.inl h2
  refine Or.inr ⟨hc, ?_⟩
  rw [det3_smul_add_smul_mid]
  rcases hα.eq_or_lt with rfl | hα
  · rw [zero_add] at h; rw [zero_mul, zero_add]; exact mul_pos h h2
  · exact add_pos_of_pos_of_nonneg (mul_pos hα h1) (mul_nonneg hβ h2.le)

/-- For a fixed symmetry and view the opening directions form a convex cone. -/
theorem Opening.combo {d d' : ι → ℝ³} {ω ω' τ τ' : ℝ³} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : 0 < α + β) (h1 : Opening g σ w T x d ω τ) (h2 : Opening g σ w T x d' ω' τ') :
    Opening g σ w T x (α • d + β • d') (α • ω + β • ω') (α • τ + β • τ') := by
  intro i
  obtain ⟨a0, a1, a2, a3⟩ := h1 i
  obtain ⟨-, b1, b2, b3⟩ := h2 i
  rw [openVel_comb]
  exact ⟨a0, a1.combo hα hβ h b1, a2.combo hα hβ h b2, a3.combo hα hβ h b3⟩

/-- A displacement that keeps the symmetry changes nothing to first order. -/
theorem Opening.add_symmetric {d f : ι → ℝ³} {ω τ : ℝ³} (h : Opening g σ w T x d ω τ)
    (hf : ∀ i, g.toEuclideanLin (f i) = f (σ i)) : Opening g σ w T x (d + f) ω τ := by
  have e : ∀ i, openVel g σ x (d + f) ω τ i = openVel g σ x d ω τ i := by
    intro i
    simp only [openVel, Pi.add_apply, map_add, hf]
    abel
  intro i
  rw [e]
  exact h i

end cone

/-- The perturbed inner point is strictly left of the perturbed side, uniformly near the base solid. -/
theorem LeftOf.eventually [Finite ι] {x₀ : ι → ℝ³} {w : ℝ³} {c a b : ι} {A : Type*} [TopologicalSpace A]
    {e : A → ℝ} {x d : A → ι → ℝ³} {q : A → ℝ³} {z₀ : A} (he : Continuous e) (hx : Continuous x)
    (hd : Continuous d) (hq : Continuous q) (e0 : e z₀ = 0) (hx0 : x z₀ = x₀)
    (h : LeftOf x₀ w (q z₀ - d z₀ c) c a b) :
    ∀ᶠ z in 𝓝 z₀, 0 < e z → 0 < det3 ((x z b + e z • d z b) - (x z a + e z • d z a))
      ((x z c + e z • q z) - (x z a + e z • d z a)) w := by
  have hp : ∀ j, Continuous fun z => x z j + e z • d z j := fun j =>
    ((continuous_apply j).comp hx).add (he.smul ((continuous_apply j).comp hd))
  have hside : Continuous fun z => (x z b + e z • d z b) - (x z a + e z • d z a) := (hp b).sub (hp a)
  rcases h with h | ⟨hc, h⟩
  · have hcont := hside.det3 ((((continuous_apply c).comp hx).add (he.smul hq)).sub (hp a))
      (continuous_const (y := w))
    refine (hcont.continuousAt.eventually (lt_mem_nhds ?_)).mono fun z hz _ => hz
    simpa [e0, hx0] using h
  · have hcont := hside.det3 (hq.sub ((continuous_apply c).comp hd)) (continuous_const (y := w))
    refine (hcont.continuousAt.eventually (lt_mem_nhds (a := 0) ?_)).mono fun z hz hez => ?_
    · simpa [e0, hx0] using h
    · have key : det3 ((x z b + e z • d z b) - (x z a + e z • d z a))
          ((x z c + e z • q z) - (x z a + e z • d z a)) w =
          e z * det3 ((x z b + e z • d z b) - (x z a + e z • d z a)) (q z - d z c) w := by
        rcases hc with rfl | rfl <;>
          simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three] <;> ring
      rw [key]
      exact mul_pos hez hz

/-- **A first-order opening gives passages, uniformly.** -/
theorem eventually_isRupert_of_opening [Fintype ι] [DecidableEq ℝ³] {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : g ∈ Matrix.orthogonalGroup (Fin 3) ℝ) {σ : ι → ι} {w : ℝ³} (hw : w ≠ 0)
    {T : ι → Fin 3 → ι} {x₀ d₀ : ι → ℝ³} {ω τ : ℝ³} (h : Opening g σ w T x₀ d₀ ω τ) :
    ∀ᶠ z : (ℝ × (ι → ℝ³)) × (ι → ℝ³) in 𝓝 ((0, x₀), d₀), 0 < z.1.1 →
      (∀ i, g.toEuclideanLin (z.1.2 i) = z.1.2 (σ i)) →
      IsRupert (univ.image (z.1.2 + z.1.1 • z.2)) := by
  let q : ι → (ℝ × (ι → ℝ³)) × (ι → ℝ³) → ℝ³ := fun i z =>
    g.toEuclideanLin (z.2 i) + turn ω z.1.1 (z.1.2 (σ i) + z.1.1 • g.toEuclideanLin (z.2 i)) + τ
  have hgc : Continuous g.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
  have he : Continuous fun z : (ℝ × (ι → ℝ³)) × (ι → ℝ³) => z.1.1 := by fun_prop
  have hx : Continuous fun z : (ℝ × (ι → ℝ³)) × (ι → ℝ³) => z.1.2 := by fun_prop
  have hd : Continuous fun z : (ℝ × (ι → ℝ³)) × (ι → ℝ³) => z.2 := by fun_prop
  have hq : ∀ i, Continuous (q i) := fun i => by
    have h1 : Continuous fun z : (ℝ × (ι → ℝ³)) × (ι → ℝ³) => g.toEuclideanLin (z.2 i) :=
      hgc.comp ((continuous_apply i).comp hd)
    exact (h1.add (Continuous.turn ω he (((continuous_apply (σ i)).comp hx).add (he.smul h1)))).add
      continuous_const
  have hv : ∀ i, q i ((0, x₀), d₀) - d₀ (σ i) = openVel g σ x₀ d₀ ω τ i := fun i => by
    simp [q, turn_zero, openVel]
  have hbase : ∀ i, ∀ᶠ z : (ℝ × (ι → ℝ³)) × (ι → ℝ³) in 𝓝 ((0, x₀), d₀),
      0 < det3 ((z.1.2 (T i 1) + z.1.1 • z.2 (T i 1)) - (z.1.2 (T i 0) + z.1.1 • z.2 (T i 0)))
        ((z.1.2 (T i 2) + z.1.1 • z.2 (T i 2)) - (z.1.2 (T i 0) + z.1.1 • z.2 (T i 0))) w := by
    intro i
    have hp : ∀ j, Continuous fun z : (ℝ × (ι → ℝ³)) × (ι → ℝ³) => z.1.2 j + z.1.1 • z.2 j := by
      intro j; fun_prop
    have hcont := ((hp (T i 1)).sub (hp (T i 0))).det3 ((hp (T i 2)).sub (hp (T i 0)))
      (continuous_const (y := w))
    exact hcont.continuousAt.eventually (lt_mem_nhds (by simpa using (h i).1))
  have hside : ∀ i a b, LeftOf x₀ w (openVel g σ x₀ d₀ ω τ i) (σ i) a b →
      ∀ᶠ z : (ℝ × (ι → ℝ³)) × (ι → ℝ³) in 𝓝 ((0, x₀), d₀), 0 < z.1.1 →
        0 < det3 ((z.1.2 b + z.1.1 • z.2 b) - (z.1.2 a + z.1.1 • z.2 a))
          ((z.1.2 (σ i) + z.1.1 • q i z) - (z.1.2 a + z.1.1 • z.2 a)) w := by
    intro i a b hab
    refine LeftOf.eventually (x₀ := x₀) he hx hd (hq i) rfl rfl ?_
    rw [hv]; exact hab
  filter_upwards [eventually_all.mpr fun i => (hbase i).and ((hside i _ _ (h i).2.1).and
    ((hside i _ _ (h i).2.2.1).and (hside i _ _ (h i).2.2.2)))] with z hz hz0 hsym
  obtain ⟨C, hC, hCz⟩ := exists_turn ω z.1.1
  refine isRupert_of_inTri (L := C * g) _ (mul_mem hC hg) (z.1.1 • τ) hw fun i =>
    ⟨T i 0, T i 1, T i 2, ?_⟩
  have e : (C * g).toEuclideanLin ((z.1.2 + z.1.1 • z.2) i) + z.1.1 • τ =
      z.1.2 (σ i) + z.1.1 • q i z := by
    rw [MinimalityExtra.tel_mul, Pi.add_apply, Pi.smul_apply, map_add, map_smul, hsym, hCz]
    simp only [q, smul_add]; abel
  rw [e]
  obtain ⟨h0, h1, h2, h3⟩ := hz i
  exact ⟨h0, h1 hz0, h2 hz0, h3 hz0⟩

/-- `d` opens the symmetric solid `x₀`, by a symmetry shared by all solids of the family `F`. -/
def Opens (F : Set (ι → ℝ³)) (x₀ d : ι → ℝ³) : Prop :=
  ∃ g ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∃ (σ : ι → ι) (w : ℝ³) (T : ι → Fin 3 → ι) (ω τ : ℝ³),
    w ≠ 0 ∧ (∀ x ∈ F, ∀ i, g.toEuclideanLin (x i) = x (σ i)) ∧ Opening g σ w T x₀ d ω τ

/-- **A common radius.** If every direction of a compact set opens `x₀`, then all solids of the family
near `x₀`, moved a little in any of these directions, are Rupert, with one bound for all of them. -/
theorem exists_radius_of_openings [Fintype ι] [DecidableEq ℝ³] {F K : Set (ι → ℝ³)} (hK : IsCompact K)
    {x₀ : ι → ℝ³} (h : ∀ d ∈ K, Opens F x₀ d) :
    ∃ r > 0, ∀ x ∈ F, dist x x₀ < r → ∀ ε, 0 < ε → ε < r → ∀ d ∈ K,
      IsRupert (univ.image (x + ε • d)) := by
  have hev : ∀ᶠ y : ℝ × (ι → ℝ³) in 𝓝 (0, x₀), ∀ d ∈ K, 0 < y.1 → y.2 ∈ F →
      IsRupert (univ.image (y.2 + y.1 • d)) := by
    refine hK.eventually_forall_of_forall_eventually fun d hd => ?_
    obtain ⟨g, hg, σ, w, T, ω, τ, hw, hF, ho⟩ := h d hd
    filter_upwards [eventually_isRupert_of_opening hg hw ho] with z hz h0 hzF
    exact hz h0 (hF _ hzF)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨r, hr, fun x hx hxr ε h0 hε d hd => hball (y := (ε, x)) ?_ d hd h0 hx⟩
  rw [Prod.dist_eq]
  exact max_lt (by simpa [abs_of_pos h0] using hε) hxr

end SymOpen
