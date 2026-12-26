module

public import Compact.Symmetry

@[expose] public section

/-!
# Groups of symmetries

A group of symmetries is a finite set of orthogonal matrices with real entries (`IsFiniteGroup`), and it acts on a solid if its elements map vertices to vertices (`Acts`).

There are two ways to get one. For a solid with integer vertices, a list of integer matrices (`perms`, `tetra`), where the kernel checks everything. For any solid, all orthogonal
matrices that map vertices to vertices (`symmetries`): there is nothing to check.
-/

namespace Compact

open scoped Matrix

variable {J : Type*}

/-- A finite group of orthogonal matrices. -/
structure IsFiniteGroup (G : Set (Matrix (Fin 3) (Fin 3) ℝ)) : Prop where
  finite : G.Finite
  one : 1 ∈ G
  orth : ∀ g ∈ G, g * gᵀ = 1
  mul : ∀ g ∈ G, ∀ h ∈ G, g * h ∈ G
  inv : ∀ g ∈ G, gᵀ ∈ G

/-- The matrices map vertices to vertices. -/
def Acts (G : Set (Matrix (Fin 3) (Fin 3) ℝ)) (V : J → Fin 3 → ℝ) : Prop := ∀ g ∈ G, ∀ i, ∃ i', g *ᵥ V i = V i'

theorem IsFiniteGroup.det_eq {G : Set (Matrix (Fin 3) (Fin 3) ℝ)} (hG : IsFiniteGroup G) {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : g ∈ G) : g.det = 1 ∨ g.det = -1 := by
  have h := congrArg Matrix.det (hG.orth g hg)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact mul_self_eq_one_iff.mp h

/-! ### All symmetries of a solid -/

/-- The orthogonal matrices that map vertices to vertices. -/
def symmetries (V : J → Fin 3 → ℝ) : Set (Matrix (Fin 3) (Fin 3) ℝ) := {g | g * gᵀ = 1 ∧ ∀ i, ∃ i', g *ᵥ V i = V i'}

theorem acts_symmetries (V : J → Fin 3 → ℝ) : Acts (symmetries V) V := fun _ hg => hg.2

/-- The vertices span the space, if only 0 is orthogonal to all of them. -/
theorem span_eq_top {V : J → Fin 3 → ℝ} (h0 : ∀ {a : Fin 3 → ℝ}, (∀ j, a ⬝ᵥ V j = 0) → a = 0) : Submodule.span ℝ (Set.range V) = ⊤ := by
  by_contra hV
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hV)
  have e : ∀ v, f v = (fun i => f (Pi.single i 1)) ⬝ᵥ v := fun v => by
    rw [LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]; congr 2; funext j; simp [Pi.single_apply, eq_comm]
  have h1 := h0 fun j => (e _).symm.trans (hle (Submodule.subset_span ⟨j, rfl⟩))
  exact hf (LinearMap.ext fun v => by rw [e, h1, zero_dotProduct, LinearMap.zero_apply])

theorem symmetries_group [Finite J] {V : J → Fin 3 → ℝ} (hV : Submodule.span ℝ (Set.range V) = ⊤) : IsFiniteGroup (symmetries V) where
  finite := by
    -- the images of the vertices determine the matrix
    refine Set.Finite.of_injOn (f := fun g i => g *ᵥ V i) (t := {f | ∀ i, f i ∈ Set.range V}) (fun g hg i => (hg.2 i).imp fun _ h => h.symm) (fun g _ h _ e => ?_)
      (Set.Finite.pi' fun _ => Set.finite_range V)
    refine Matrix.toLin'.injective (LinearMap.ext_on_range hV fun i => ?_)
    simpa using congrFun e i
  one := ⟨by simp, fun i => ⟨i, by simp⟩⟩
  orth _ hg := hg.1
  mul g hg h hh := by
    refine ⟨by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc h, hh.1, Matrix.one_mul, hg.1], fun i => ?_⟩
    obtain ⟨j, hj⟩ := hh.2 i
    obtain ⟨k, hk⟩ := hg.2 j
    exact ⟨k, by rw [← Matrix.mulVec_mulVec, hj, hk]⟩
  inv g hg := by
    have o : gᵀ * g = 1 := mul_eq_one_comm.mp hg.1
    have c : ∀ x, gᵀ *ᵥ (g *ᵥ x) = x := fun x => by rw [Matrix.mulVec_mulVec, o, Matrix.one_mulVec]
    refine ⟨by rw [Matrix.transpose_transpose, o], fun i => ?_⟩
    -- an injective map of the finite set of vertices to itself is surjective
    have m : Set.MapsTo (g *ᵥ ·) (Set.range V) (Set.range V) := by
      rintro _ ⟨i, rfl⟩
      exact (hg.2 i).imp fun _ h => h.symm
    have s := ((Set.finite_range V).injOn_iff_bijOn_of_mapsTo m).mp fun x _ y _ e => by rw [← c x, ← c y]; exact congrArg _ e
    obtain ⟨_, ⟨j, rfl⟩, h⟩ := s.surjOn ⟨i, rfl⟩
    exact ⟨j, by rw [← h, c]⟩

/-! ### Integer matrices -/

/-- An integer matrix as a real one. -/
abbrev real (g : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℝ := g.map (Int.castRingHom ℝ)

/-- The real matrices of a list. -/
def reals (L : List (Matrix (Fin 3) (Fin 3) ℤ)) : Set (Matrix (Fin 3) (Fin 3) ℝ) := {g | ∃ k ∈ L, real k = g}

/-- The list is a group. -/
structure IsIntegerGroup (L : List (Matrix (Fin 3) (Fin 3) ℤ)) : Prop where
  one : 1 ∈ L
  orth : ∀ g ∈ L, g * gᵀ = 1
  mul : ∀ g ∈ L, ∀ h ∈ L, g * h ∈ L
  inv : ∀ g ∈ L, gᵀ ∈ L

theorem IsIntegerGroup.isFiniteGroup {L : List (Matrix (Fin 3) (Fin 3) ℤ)} (h : IsIntegerGroup L) : IsFiniteGroup (reals L) where
  finite := (L.toFinset.finite_toSet.image real).subset fun _ ⟨k, hk, e⟩ => ⟨k, by simpa using hk, e⟩
  one := ⟨1, h.one, by simp [real]⟩
  orth := by rintro _ ⟨k, hk, rfl⟩; rw [real, ← Matrix.transpose_map, ← Matrix.map_mul, h.orth k hk]; simp
  mul := by rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩; exact ⟨k * l, h.mul k hk l hl, Matrix.map_mul⟩
  inv := by rintro _ ⟨k, hk, rfl⟩; exact ⟨kᵀ, h.inv k hk, Matrix.transpose_map⟩

theorem real_det (g : Matrix (Fin 3) (Fin 3) ℤ) : (real g).det = g.det := ((Int.castRingHom ℝ).map_det g).symm

/-- The image of an integer point. -/
def apply (g : Matrix (Fin 3) (Fin 3) ℤ) (v : Pt) : Pt :=
  (g 0 0 * v.1 + g 0 1 * v.2.1 + g 0 2 * v.2.2, g 1 0 * v.1 + g 1 1 * v.2.1 + g 1 2 * v.2.2, g 2 0 * v.1 + g 2 1 * v.2.1 + g 2 2 * v.2.2)

theorem real_vec (g : Matrix (Fin 3) (Fin 3) ℤ) (v : Pt) : real g *ᵥ vec v = vec (apply g v) := by
  funext i; fin_cases i <;> simp [vec, apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The solid has the symmetries. -/
def Solid.HasSymmetry (P : Solid) (L : List (Matrix (Fin 3) (Fin 3) ℤ)) : Prop := ∀ g ∈ L, ∀ v ∈ P.pts, apply g v ∈ P.pts

instance (P : Solid) (L : List (Matrix (Fin 3) (Fin 3) ℤ)) : Decidable (P.HasSymmetry L) := by unfold Solid.HasSymmetry; infer_instance

theorem Solid.HasSymmetry.acts {P : Solid} {L : List (Matrix (Fin 3) (Fin 3) ℤ)} (h : P.HasSymmetry L) : Acts (reals L) P.vert := by
  rintro _ ⟨g, hg, rfl⟩ i
  obtain ⟨i', hi⟩ := P.mem_vert (h g hg P.pts[i] (List.getElem_mem _))
  exact ⟨i', by rw [hi, ← real_vec]; rfl⟩

/-! ### The permutations of the coordinates, and the tetrahedron -/

namespace Symmetry

/-- The permutations of the coordinates. -/
def perms : List (Matrix (Fin 3) (Fin 3) ℤ) :=
  [!![1, 0, 0; 0, 1, 0; 0, 0, 1], !![0, 1, 0; 0, 0, 1; 1, 0, 0], !![0, 0, 1; 1, 0, 0; 0, 1, 0],
   !![1, 0, 0; 0, 0, 1; 0, 1, 0], !![0, 0, 1; 0, 1, 0; 1, 0, 0], !![0, 1, 0; 1, 0, 0; 0, 0, 1]]

theorem perms_nonneg : ∀ g ∈ perms, ∀ k : Fin 3 × Fin 3, 0 ≤ g k.1 k.2 := by decide +kernel

theorem perms_group : IsIntegerGroup perms := ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The changes of an even number of signs. -/
def signs : List (Matrix (Fin 3) (Fin 3) ℤ) :=
  [!![1, 0, 0; 0, 1, 0; 0, 0, 1], !![1, 0, 0; 0, -1, 0; 0, 0, -1], !![-1, 0, 0; 0, 1, 0; 0, 0, -1], !![-1, 0, 0; 0, -1, 0; 0, 0, 1]]

theorem signs_diag : ∀ d ∈ signs, d = Matrix.diagonal d.diag := by decide +kernel

/-- The symmetries of the tetrahedron: the permutations of the coordinates, with an even number of changes of the sign. -/
def tetra : List (Matrix (Fin 3) (Fin 3) ℤ) := signs.flatMap fun d => perms.map (· * d)

theorem tetra_group : IsIntegerGroup tetra := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Symmetry

/-- All permutations of the coordinates are symmetries. -/
abbrev Solid.Symmetric (P : Solid) : Prop := P.HasSymmetry Symmetry.perms

end Compact

end
