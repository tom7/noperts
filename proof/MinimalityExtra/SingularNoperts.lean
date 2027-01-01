module

public import MinimalityExtra
public import MinimalityExtra.RupertStable
public import MinimalityExtra.TarskiSeidenberg
public import Nopert
public import Rupert.Similar
public import Mathlib.Topology.MetricSpace.Similarity
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# For each number of vertices, only finitely many noperts are isolated

A nopert, given by its points `p : Fin n → ℝ³`, is *isolated* if every nopert close to it (point by point) is similar
to it. The space of all `p` has a countable basis, so there are at most countably many isolated noperts up to
similarity. "`p` is an isolated nopert" can be written with polynomial inequalities in the coordinates, the logical
connectives, and quantifiers over real numbers. So for all `i`, `j` the numbers `|p i - p j|² / ∑ |p k - p l|²` of the
isolated noperts form a set of real numbers of that kind. By the theorem of Tarski and Seidenberg such a set is a finite
union of points and intervals. It is countable, so it is finite. These numbers determine `p` up to similarity.

Only a few closure properties of the semialgebraic sets are used (`TameFamily`), so the proof works for any family of
sets that has them.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset

namespace MinimalityExtra

/-- A family of subsets of `ℝ^m`, for all `m`, that contains the sets `{x | 0 < q x}` for polynomials `q`, is closed
under complements, intersections and the projections that drop the first coordinate, and whose countable members in
`ℝ^1` are finite. The semialgebraic sets have these properties (the projections: Tarski and Seidenberg). So do the
definable sets of any o-minimal expansion of the real field. -/
structure TameFamily (S : ∀ m : ℕ, Set (Fin m → ℝ) → Prop) : Prop where
  pos : ∀ {m} (q : MvPolynomial (Fin m) ℝ), S m {x | 0 < MvPolynomial.eval x q}
  compl : ∀ {m} {s : Set (Fin m → ℝ)}, S m s → S m sᶜ
  inter : ∀ {m} {s t : Set (Fin m → ℝ)}, S m s → S m t → S m (s ∩ t)
  proj : ∀ {m} {s : Set (Fin (m + 1) → ℝ)}, S (m + 1) s → S m {x | ∃ t : ℝ, Fin.cons t x ∈ s}
  finite_of_countable : ∀ {s : Set (Fin 1 → ℝ)}, S 1 s → s.Countable → s.Finite

/-- The semialgebraic sets form a tame family. -/
theorem tameFamily_isSemialgebraic : TameFamily fun m => IsSemialgebraic (σ := Fin m) where
  pos := .pos
  compl := .compl
  inter := .inter
  proj h := by simpa only [Fin.insertNth_zero'] using h.exists_insertNth 0
  finite_of_countable h hc := h.finite_of_countable_pi hc

namespace SingularNoperts

/-! ## Polynomial functions and definable predicates on real vector spaces -/

section Definable

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- The polynomial functions on a real vector space. -/
inductive Poly : (E → ℝ) → Prop
  | lin {f : E → ℝ} (h : IsLinearMap ℝ f) : Poly f
  | const (c : ℝ) : Poly fun _ => c
  | add {f g : E → ℝ} : Poly f → Poly g → Poly fun x => f x + g x
  | mul {f g : E → ℝ} : Poly f → Poly g → Poly fun x => f x * g x

namespace Poly

theorem sub {f g : E → ℝ} (hf : Poly f) (hg : Poly g) : Poly fun x => f x - g x := by
  simpa [sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem pow {f : E → ℝ} (hf : Poly f) (k : ℕ) : Poly fun x => f x ^ k := by
  induction k with
  | zero => simpa using const (E := E) 1
  | succ k ih => simpa [pow_succ] using ih.mul hf

theorem sum {ι : Type} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i, Poly (f i)) : Poly fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (E := E) 0
  | insert a s ha ih => simpa [Finset.sum_insert ha] using (hf a).add ih

theorem comp {f : E → ℝ} (hf : Poly f) (l : F →ₗ[ℝ] E) : Poly fun x => f (l x) := by
  induction hf with
  | lin h => exact lin (h.mk'.comp l).isLinear
  | const c => exact const c
  | add _ _ h1 h2 => exact h1.add h2
  | mul _ _ h1 h2 => exact h1.mul h2

theorem fst {f : E → ℝ} (hf : Poly f) : Poly fun z : E × F => f z.1 := hf.comp (LinearMap.fst ℝ E F)

/-- In linear coordinates a polynomial function is given by a polynomial. -/
theorem exists_mvPolynomial {f : E → ℝ} (hf : Poly f) {m : ℕ} (e : (Fin m → ℝ) ≃ₗ[ℝ] E) :
    ∃ q : MvPolynomial (Fin m) ℝ, ∀ x, f (e x) = MvPolynomial.eval x q := by
  induction hf with
  | @lin f h =>
    refine ⟨∑ i, MvPolynomial.C (f (e (Pi.single i 1))) * MvPolynomial.X i, fun x => ?_⟩
    have := LinearMap.pi_apply_eq_sum_univ (h.mk'.comp e.toLinearMap) x
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [smul_eq_mul, mul_comm]
    congr 1
    have h2 : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
      ext j
      simp [Pi.single_apply, eq_comm]
    exact congrArg (fun y => f (e y)) h2
  | const c => exact ⟨MvPolynomial.C c, fun x => by simp⟩
  | add _ _ h1 h2 =>
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact ⟨a + b, fun x => by simp [ha, hb]⟩
  | mul _ _ h1 h2 =>
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact ⟨a * b, fun x => by simp [ha, hb]⟩

end Poly

/-- Proves that a function is polynomial; `h` says so for the functions that are not linear by definition. -/
macro "poly" h:term : tactic => `(tactic| repeat (first
  | exact $h _ _
  | exact Poly.const _
  | exact Poly.lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | (refine Poly.sum _ fun _ => ?_)
  | with_reducible refine Poly.sub ?_ ?_
  | with_reducible refine Poly.add ?_ ?_
  | with_reducible refine Poly.mul ?_ ?_
  | with_reducible refine Poly.pow ?_ _))

/-- A predicate on a real vector space is definable if in all linear coordinates it is a set of the family. -/
def Dfn (S : ∀ m : ℕ, Set (Fin m → ℝ) → Prop) (P : E → Prop) : Prop :=
  ∀ (m : ℕ) (e : (Fin m → ℝ) ≃ₗ[ℝ] E), S m {x | P (e x)}

variable {S : ∀ m : ℕ, Set (Fin m → ℝ) → Prop}

namespace Dfn

theorem congr {P Q : E → Prop} (hQ : Dfn S Q) (h : ∀ x, P x ↔ Q x) : Dfn S P := by
  rwa [show P = Q from funext fun x => propext (h x)]

theorem equiv {P : E → Prop} (hP : Dfn S P) (l : F ≃ₗ[ℝ] E) : Dfn S fun x => P (l x) :=
  fun m e => hP m (e.trans l)

theorem lt (hS : TameFamily S) {f g : E → ℝ} (hf : Poly f) (hg : Poly g) : Dfn S fun x => f x < g x := by
  intro m e
  obtain ⟨a, ha⟩ := hf.exists_mvPolynomial e
  obtain ⟨b, hb⟩ := hg.exists_mvPolynomial e
  simpa [ha, hb] using hS.pos (b - a)

theorem not (hS : TameFamily S) {P : E → Prop} (hP : Dfn S P) : Dfn S fun x => ¬ P x :=
  fun m e => hS.compl (hP m e)

theorem and (hS : TameFamily S) {P Q : E → Prop} (hP : Dfn S P) (hQ : Dfn S Q) : Dfn S fun x => P x ∧ Q x :=
  fun m e => hS.inter (hP m e) (hQ m e)

theorem or (hS : TameFamily S) {P Q : E → Prop} (hP : Dfn S P) (hQ : Dfn S Q) : Dfn S fun x => P x ∨ Q x :=
  (((hP.not hS).and hS (hQ.not hS)).not hS).congr fun x => by tauto

theorem imp (hS : TameFamily S) {P Q : E → Prop} (hP : Dfn S P) (hQ : Dfn S Q) : Dfn S fun x => P x → Q x :=
  ((hP.and hS (hQ.not hS)).not hS).congr fun x => by tauto

theorem le (hS : TameFamily S) {f g : E → ℝ} (hf : Poly f) (hg : Poly g) : Dfn S fun x => f x ≤ g x :=
  ((lt hS hg hf).not hS).congr fun _ => not_lt.symm

theorem eq (hS : TameFamily S) {f g : E → ℝ} (hf : Poly f) (hg : Poly g) : Dfn S fun x => f x = g x :=
  ((le hS hf hg).and hS (le hS hg hf)).congr fun _ => le_antisymm_iff

theorem all_fin (hS : TameFamily S) {ι : Type} [Fintype ι] {P : ι → E → Prop} (hP : ∀ i, Dfn S (P i)) :
    Dfn S fun x => ∀ i, P i x := by
  classical
  have key : ∀ s : Finset ι, Dfn S fun x => ∀ i ∈ s, P i x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact (lt hS (.const 0) (.const 1)).congr fun x => by simp
    | insert a s ha ih => exact ((hP a).and hS ih).congr fun x => by simp
  exact (key univ).congr fun x => by simp

theorem ex_fin (hS : TameFamily S) {ι : Type} [Fintype ι] {P : ι → E → Prop} (hP : ∀ i, Dfn S (P i)) :
    Dfn S fun x => ∃ i, P i x :=
  ((all_fin hS fun i => (hP i).not hS).not hS).congr fun x => by simp

/-- Coordinates on `E × ℝ` from coordinates on `E`; the new coordinate comes first. -/
def consEquiv {m : ℕ} (e : (Fin m → ℝ) ≃ₗ[ℝ] E) : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] E × ℝ where
  toFun z := (e (Fin.tail z), z 0)
  invFun y := Fin.cons y.2 (e.symm y.1)
  map_add' x y := by
    ext
    · exact e.map_add _ _
    · rfl
  map_smul' c x := by
    ext
    · exact e.map_smul _ _
    · rfl
  left_inv z := by simp
  right_inv y := by simp

theorem ex_real (hS : TameFamily S) {P : E → ℝ → Prop} (hP : Dfn S fun z : E × ℝ => P z.1 z.2) :
    Dfn S fun x => ∃ t, P x t := by
  intro m e
  have := hS.proj (hP _ (consEquiv e))
  simpa [consEquiv] using this

/-- Regroups the last coordinates: `((x, t), y) ↦ (x, (t, y))`. -/
def assocEquiv (E : Type) [AddCommGroup E] [Module ℝ E] (k : ℕ) :
    ((E × ℝ) × (Fin k → ℝ)) ≃ₗ[ℝ] E × (Fin (k + 1) → ℝ) where
  toFun z := (z.1.1, Fin.cons z.1.2 z.2)
  invFun y := ((y.1, y.2 0), Fin.tail y.2)
  map_add' x y := by
    refine Prod.ext rfl (funext fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  map_smul' c x := by
    refine Prod.ext rfl (funext fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  left_inv z := by simp
  right_inv y := by simp

theorem ex_pi (hS : TameFamily S) (k : ℕ) : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {P : E → (Fin k → ℝ) → Prop},
    (Dfn S fun z : E × (Fin k → ℝ) => P z.1 z.2) → Dfn S fun x => ∃ y, P x y := by
  induction k with
  | zero =>
    intro E _ _ P hP
    refine (hP.equiv (LinearEquiv.prodUnique (R := ℝ) (M := E) (M₂ := Fin 0 → ℝ)).symm).congr fun x => ?_
    refine ⟨fun ⟨y, hy⟩ => ?_, fun h => ⟨_, h⟩⟩
    rwa [Subsingleton.elim y ((LinearEquiv.prodUnique (R := ℝ) (M := E) (M₂ := Fin 0 → ℝ)).symm x).2] at hy
  | succ k ih =>
    intro E _ _ P hP
    have h1 := ih (P := fun (z : E × ℝ) y => P z.1 (Fin.cons z.2 y)) (hP.equiv (assocEquiv E k))
    refine (ex_real hS (P := fun x t => ∃ y : Fin k → ℝ, P x (Fin.cons t y)) h1).congr fun x => ?_
    exact Fin.exists_fin_succ_pi

/-- Quantifiers over a finite-dimensional space preserve definability. -/
theorem ex [Module.Finite ℝ F] (hS : TameFamily S) {P : E → F → Prop} (hP : Dfn S fun z : E × F => P z.1 z.2) :
    Dfn S fun x => ∃ y, P x y := by
  let b := (Module.finBasis ℝ F).equivFun
  refine (ex_pi hS _ (P := fun x y => P x (b.symm y))
    (hP.equiv ((LinearEquiv.refl ℝ E).prodCongr b.symm))).congr fun x => ?_
  exact b.symm.surjective.exists

theorem all [Module.Finite ℝ F] (hS : TameFamily S) {P : E → F → Prop} (hP : Dfn S fun z : E × F => P z.1 z.2) :
    Dfn S fun x => ∀ y, P x y :=
  ((ex hS (P := fun x y => ¬ P x y) (hP.not hS)).not hS).congr fun x => by simp

end Dfn

/-- A countable definable set of real numbers is finite. -/
theorem finite_of_dfn (hS : TameFamily S) {T : Set ℝ} (hT : Dfn S fun t => t ∈ T) (hc : T.Countable) : T.Finite := by
  let e := LinearEquiv.funUnique (Fin 1) ℝ ℝ
  have h := hS.finite_of_countable (hT 1 e) (hc.preimage e.injective)
  refine (h.image e).subset fun t ht => ⟨e.symm t, ?_, by simp⟩
  simpa using ht

end Definable

/-! ## The conditions as formulas -/

variable {n : ℕ}

/-- A family whose hull has interior points does not lie in a plane. -/
theorem _root_.MinimalityExtra.not_coplanar_of_interior_range {m : ℕ} {q : Fin m → ℝ³}
    (h : (interior (convexHull ℝ (Set.range q))).Nonempty) : ¬ Coplanar ℝ ((Finset.univ.image q : Finset ℝ³) : Set ℝ³) := by
  rw [not_coplanar_iff_interior_convexHull_nonempty, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact h

/-- The points of a nopert have a hull with interior points. -/
theorem _root_.MinimalityExtra.SpansNopert.interior_nonempty {m : ℕ} {q : Fin m → ℝ³} (h : SpansNopert q) :
    (interior (convexHull ℝ (Set.range q))).Nonempty := by
  have := IsNopert.interior_nonempty h
  rwa [Finset.coe_image, Finset.coe_univ, Set.image_univ] at this

theorem spansNopert_iff (p : Fin n → ℝ³) : SpansNopert p ↔ ¬ Coplanar ℝ (Set.range p) ∧ ¬ IsRupert (univ.image p) := by
  rw [SpansNopert, IsNopert, Finset.coe_image, Finset.coe_univ, Set.image_univ]

/-- The square of the distance of two of the points. -/
def sq (p : Fin n → ℝ³) (i j : Fin n) : ℝ := ∑ k, (p i k - p j k) ^ 2

theorem dist_sq (x y : ℝ³) : dist x y ^ 2 = ∑ k, (x k - y k) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Real.dist_eq, sq_abs]

theorem dist_sq2 (x y : EuclideanSpace ℝ (Fin 2)) : dist x y ^ 2 = ∑ k, (x k - y k) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Real.dist_eq, sq_abs]

theorem similar_iff (q p : Fin n → ℝ³) : Similar q p ↔ ∃ r : ℝ, 0 < r ∧ ∀ i j, sq q i j = r ^ 2 * sq p i j := by
  rw [similar_iff_exists_pos_dist_eq]
  refine exists_congr fun r => and_congr_right fun hr => forall_congr' fun i => forall_congr' fun j => ?_
  rw [sq, sq, ← dist_sq, ← dist_sq, ← mul_pow, pow_left_inj₀ dist_nonneg (by positivity) two_ne_zero]

theorem coplanar_iff (p : Fin n → ℝ³) : Coplanar ℝ (Set.range p) ↔
    ∃ N : ℝ³, (∃ k, N k ≠ 0) ∧ ∀ i j, ∑ k, N k * (p i k - p j k) = 0 := by
  have hin : ∀ N x y : ℝ³, ⟪N, x - y⟫ = ∑ k, N k * (x k - y k) := by
    intro N x y
    simp [PiLp.inner_apply, mul_comm]
  have hne : ∀ N : ℝ³, N ≠ 0 ↔ ∃ k, N k ≠ 0 := by
    intro N
    rw [← not_iff_not]
    push Not
    exact ⟨fun h k => by simp [h], fun h => by ext k; simpa using h k⟩
  have h3 : ∀ K : Submodule ℝ ℝ³, Module.finrank ℝ K ≤ 2 ↔ K ≠ ⊤ := by
    intro K
    have h := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)
    constructor
    · rintro h2 rfl
      rw [finrank_top, h] at h2
      omega
    · intro hK
      have := Submodule.finrank_lt hK
      omega
  rw [coplanar_iff_finrank_le_two, h3]
  simp_rw [← hin, ← hne]
  constructor
  · intro hK
    obtain ⟨N, hN, hN0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot fun h0 => hK (Submodule.orthogonal_eq_bot_iff.mp h0)
    exact ⟨N, hN0, fun i j => Submodule.inner_left_of_mem_orthogonal
      (vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self j)) hN⟩
  · rintro ⟨N, hN, h⟩ hK
    have hle : vectorSpan ℝ (Set.range p) ≤ (ℝ ∙ N)ᗮ := by
      rw [vectorSpan, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (h i j)
    rw [hK] at hle
    exact hN (inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle (Submodule.mem_top (x := N)))))

/-- The hull of finitely many points consists of their weighted means. -/
theorem mem_hull_range {V : Type} [AddCommGroup V] [Module ℝ V] (q : Fin n → V) (w : V) :
    w ∈ convexHull ℝ (Set.range q) ↔ ∃ c : Fin n → ℝ, (∀ j, 0 ≤ c j) ∧ ∑ j, c j = 1 ∧ ∑ j, c j • q j = w := by
  constructor
  · intro hw
    refine convexHull_min (t := {w | ∃ c : Fin n → ℝ, (∀ j, 0 ≤ c j) ∧ ∑ j, c j = 1 ∧ ∑ j, c j • q j = w}) ?_ ?_ hw
    · rintro _ ⟨i, rfl⟩
      refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, by simp, by simp⟩
      dsimp only
      split_ifs <;> norm_num
    · rintro _ ⟨c, h0, h1, rfl⟩ _ ⟨d, k0, k1, rfl⟩ a b ha hb hab
      refine ⟨fun j => a * c j + b * d j, fun j => add_nonneg (mul_nonneg ha (h0 j)) (mul_nonneg hb (k0 j)), ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, k1, mul_one, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  · rintro ⟨c, h0, h1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun j _ => h0 j) h1 fun j _ => subset_convexHull ℝ _ ⟨j, rfl⟩

/-- The equations for a rotation matrix. -/
def Rot (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (∀ i j, ∑ k, A i k * A j k = if i = j then 1 else 0) ∧
    A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 + A 0 1 * A 1 2 * A 2 0 +
      A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 = 1

theorem mem_SO_iff (A : Matrix (Fin 3) (Fin 3) ℝ) : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ↔ Rot A := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff, Matrix.det_fin_three, Rot, ← Matrix.ext_iff]
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem gL_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ³) (c : Fin 2) :
    RupertStab.gL A x c = ∑ k, A c.castSucc k * x k := by
  change proj_xy (A.toEuclideanLin x) c = _
  fin_cases c <;> simp [proj_xy, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- "The point `z` is in the interior of the hull of the points `B (p j)`, seen from above", as a formula. -/
def Inside (p : Fin n → ℝ³) (B : Matrix (Fin 3) (Fin 3) ℝ) (z : Fin 2 → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ w : Fin 2 → ℝ, ∑ c, (w c - z c) ^ 2 < δ →
    ∃ a : Fin n → ℝ, (∀ j, 0 ≤ a j) ∧ ∑ j, a j = 1 ∧ ∀ c, ∑ j, a j * ∑ k, B c.castSucc k * p j k = w c

theorem inside_iff (p : Fin n → ℝ³) (B : Matrix (Fin 3) (Fin 3) ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ interior (convexHull ℝ (Set.range fun j => RupertStab.gL B (p j))) ↔ Inside p B z := by
  have hm : ∀ w : EuclideanSpace ℝ (Fin 2), w ∈ convexHull ℝ (Set.range fun j => RupertStab.gL B (p j)) ↔
      ∃ a : Fin n → ℝ, (∀ j, 0 ≤ a j) ∧ ∑ j, a j = 1 ∧ ∀ c, ∑ j, a j * ∑ k, B c.castSucc k * p j k = w c := by
    intro w
    rw [mem_hull_range]
    refine exists_congr fun a => and_congr_right fun _ => and_congr_right fun _ => ?_
    simp_rw [← gL_apply]
    constructor
    · rintro rfl c
      simp
    · intro h
      ext c
      simpa using h c
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  constructor
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε ^ 2, by positivity, fun w hw => (hm (WithLp.toLp 2 w)).1 (h ?_)⟩
    rw [Metric.mem_ball, ← pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero, dist_sq2]
    exact hw
  · rintro ⟨δ, hδ, h⟩
    refine ⟨√δ, Real.sqrt_pos.2 hδ, fun w hw => (hm w).2 (h w ?_)⟩
    rw [Metric.mem_ball, ← pow_lt_pow_iff_left₀ dist_nonneg (Real.sqrt_nonneg _) two_ne_zero, dist_sq2,
      Real.sq_sqrt hδ.le] at hw
    exact hw

/-- Being Rupert, as a formula with polynomials in the coordinates of the points. -/
theorem isRupert_iff (p : Fin n → ℝ³) : IsRupert (univ.image p) ↔
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, ∃ o : Fin 2 → ℝ, ∃ B : Matrix (Fin 3) (Fin 3) ℝ, Rot A ∧ Rot B ∧
      ∀ i, Inside p B fun c => o c + ∑ k, A c.castSucc k * p i k := by
  have key : ∀ (A B : Matrix (Fin 3) (Fin 3) ℝ) (o : EuclideanSpace ℝ (Fin 2)),
      ({ o + proj_xy (A.toEuclideanLin x) | x ∈ convexHull ℝ ((univ.image p : Finset ℝ³) : Set ℝ³) } ⊆
        interior { proj_xy (B.toEuclideanLin x) | x ∈ convexHull ℝ ((univ.image p : Finset ℝ³) : Set ℝ³) }) ↔
      ∀ i, Inside p B fun c => o c + ∑ k, A c.castSucc k * p i k := by
    intro A B o
    have hO : { proj_xy (B.toEuclideanLin x) | x ∈ convexHull ℝ ((univ.image p : Finset ℝ³) : Set ℝ³) } =
        convexHull ℝ (Set.range fun j => RupertStab.gL B (p j)) := by
      change RupertStab.gL B '' convexHull ℝ ((univ.image p : Finset ℝ³) : Set ℝ³) = _
      rw [LinearMap.image_convexHull, coe_image, coe_univ, Set.image_univ, ← Set.range_comp]
      rfl
    have hz : ∀ i, (Inside p B fun c => o c + ∑ k, A c.castSucc k * p i k) ↔
        o + RupertStab.gL A (p i) ∈ interior (convexHull ℝ (Set.range fun j => RupertStab.gL B (p j))) := by
      intro i
      rw [inside_iff]
      simp_rw [← gL_apply]
      rfl
    rw [hO]
    simp_rw [hz]
    constructor
    · intro h i
      exact h ⟨p i, subset_convexHull ℝ _ (by simp), rfl⟩
    · intro h
      have hc := ((convex_convexHull ℝ (Set.range fun j => RupertStab.gL B (p j))).interior.translate_preimage_right
        o).linear_preimage (RupertStab.gL A)
      have hsub := convexHull_min (s := ((univ.image p : Finset ℝ³) : Set ℝ³)) (by
        intro x hx
        obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
        exact h i) hc
      rintro _ ⟨x, hx, rfl⟩
      exact hsub hx
  constructor
  · rintro ⟨A, hA, o, B, hB, h⟩
    exact ⟨A, o, B, (mem_SO_iff A).1 hA, (mem_SO_iff B).1 hB, (key A B o).1 h⟩
  · rintro ⟨A, o, B, hA, hB, h⟩
    exact ⟨A, (mem_SO_iff A).2 hA, WithLp.toLp 2 o, B, (mem_SO_iff B).2 hB, (key A B (WithLp.toLp 2 o)).2 h⟩

/-! ## Definability -/

section

variable {S : ∀ m : ℕ, Set (Fin m → ℝ) → Prop} {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The coordinates of the points `X x` are polynomial functions of `x`. -/
def PolyPts (X : E → Fin n → ℝ³) : Prop := ∀ i k, Poly fun x => X x i k

theorem PolyPts.fst {F : Type} [AddCommGroup F] [Module ℝ F] {X : E → Fin n → ℝ³} (hX : PolyPts X) :
    PolyPts fun z : E × F => X z.1 := fun i k => (hX i k).fst

theorem polyPts_snd : PolyPts fun z : E × (Fin n → ℝ³) => z.2 :=
  fun _ _ => Poly.lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem poly_sq {X : E → Fin n → ℝ³} (hX : PolyPts X) (i j : Fin n) : Poly fun x => sq (X x) i j := by
  unfold sq
  poly hX

theorem dfn_similar (hS : TameFamily S) {X Y : E → Fin n → ℝ³} (hX : PolyPts X) (hY : PolyPts Y) :
    Dfn S fun x => Similar (X x) (Y x) := by
  refine Dfn.congr ?_ fun x => similar_iff _ _
  refine Dfn.ex hS (.and hS (.lt hS (.const 0) (.lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩)) ?_)
  refine .all_fin hS fun i => .all_fin hS fun j => .eq hS (poly_sq hX i j).fst ?_
  exact (Poly.pow (.lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩) 2).mul (poly_sq hY i j).fst

theorem dfn_coplanar (hS : TameFamily S) {X : E → Fin n → ℝ³} (hX : PolyPts X) :
    Dfn S fun x => Coplanar ℝ (Set.range (X x)) := by
  refine Dfn.congr ?_ fun x => coplanar_iff _
  have h := hX.fst (F := ℝ³)
  refine Dfn.ex hS (.and hS (.ex_fin hS fun k => .not hS (.eq hS ?_ (.const 0)))
    (.all_fin hS fun i => .all_fin hS fun j => .eq hS ?_ (.const 0)))
  · poly h
  · poly h

theorem dfn_rot (hS : TameFamily S) {A : E → Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ i j, Poly fun x => A x i j) :
    Dfn S fun x => Rot (A x) := by
  refine .and hS (.all_fin hS fun i => .all_fin hS fun j => .eq hS ?_ (.const _)) (.eq hS ?_ (.const 1))
  · poly hA
  · poly hA

theorem dfn_inside (hS : TameFamily S) {X : E → Fin n → ℝ³} (hX : PolyPts X) {B : E → Matrix (Fin 3) (Fin 3) ℝ}
    (hB : ∀ i j, Poly fun x => B x i j) {z : E → Fin 2 → ℝ} (hz : ∀ c, Poly fun x => z x c) :
    Dfn S fun x => Inside (X x) (B x) (z x) := by
  refine Dfn.ex hS (.and hS (.lt hS (.const 0) ?_) (Dfn.all hS (.imp hS (.lt hS (.sum _ fun c => .pow (.sub ?_ ?_) 2) ?_)
    (Dfn.ex hS (.and hS (.all_fin hS fun j => .le hS (.const 0) ?_) (.and hS (.eq hS (.sum _ fun j => ?_) (.const 1))
      (.all_fin hS fun c => .eq hS (.sum _ fun j => .mul ?_ (.sum _ fun k => .mul ?_ ?_)) ?_)))))))
  · exact .lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact .lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact (hz c).fst.fst
  · exact .lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact .lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact .lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact .lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact (hB _ _).fst.fst.fst
  · exact (hX _ _).fst.fst.fst
  · exact .lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem dfn_isRupert (hS : TameFamily S) {X : E → Fin n → ℝ³} (hX : PolyPts X) :
    Dfn S fun x => IsRupert (univ.image (X x)) := by
  refine Dfn.congr ?_ fun x => isRupert_iff _
  have h := ((hX.fst (F := Matrix (Fin 3) (Fin 3) ℝ)).fst (F := Fin 2 → ℝ)).fst (F := Matrix (Fin 3) (Fin 3) ℝ)
  refine Dfn.ex hS (Dfn.ex hS (Dfn.ex hS (.and hS (dfn_rot hS fun i j => ?_) (.and hS (dfn_rot hS fun i j => ?_)
    (.all_fin hS fun i => dfn_inside hS h (fun i j => ?_) fun c => .add ?_ (.sum _ fun k => .mul ?_ ?_))))))
  · exact .lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact .lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact .lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact .lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact .lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact (hX _ _).fst.fst.fst

theorem dfn_isNopert (hS : TameFamily S) {X : E → Fin n → ℝ³} (hX : PolyPts X) :
    Dfn S fun x => SpansNopert (X x) := by
  refine (((dfn_coplanar hS hX).not hS).and hS ((dfn_isRupert hS hX).not hS)).congr fun x => ?_
  exact spansNopert_iff _

theorem dfn_isIsolatedNopert (hS : TameFamily S) {X : E → Fin n → ℝ³} (hX : PolyPts X) :
    Dfn S fun x => IsIsolatedNopert (X x) := by
  have h : Dfn S fun x => SpansNopert (X x) ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ q : Fin n → ℝ³, SpansNopert q →
      (∀ i, ∑ k, (q i k - X x i k) ^ 2 < ε ^ 2) → ∃ σ : Equiv.Perm (Fin n), Similar q (X x ∘ σ) := by
    refine .and hS (dfn_isNopert hS hX) (Dfn.ex hS (.and hS (.lt hS (.const 0) ?_) (Dfn.all hS (.imp hS
      (dfn_isNopert hS polyPts_snd) (.imp hS (.all_fin hS fun i => .lt hS (.sum _ fun k => .pow (.sub ?_ ?_) 2) (.pow ?_ 2))
        (.ex_fin hS fun σ => dfn_similar hS polyPts_snd fun i k => ?_))))))
    · exact .lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · exact .lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · exact (hX _ _).fst.fst
    · exact .lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    · exact (hX (σ i) k).fst.fst
  refine h.congr fun x => and_congr_right fun _ => exists_congr fun ε => and_congr_right fun hε => ?_
  refine forall_congr' fun q => imp_congr_right fun _ => imp_congr_left (forall_congr' fun i => ?_)
  rw [← dist_sq, pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero]

end

/-! ## Counting -/

/-- If the points `p` are different, it makes no difference to compare the solids as sets of points, as in the theorems
`not_isolated_*`: isolated in that sense implies `IsIsolatedNopert`. -/
theorem isIsolatedNopert_of_similar_sets {p : Fin n → ℝ³} (hinj : Function.Injective p) (hp : SpansNopert p)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ q : Fin n → ℝ³, SpansNopert q → (∀ i, dist (q i) (p i) < ε) →
      Noperts.Similar (univ.image q) (univ.image p)) : IsIsolatedNopert p := by
  have hn : ∀ᶠ q in 𝓝 p, ∀ i j, i ≠ j → q i ≠ q j := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun q h => absurd hij h
    · have h1 : IsOpen {q : Fin n → ℝ³ | q i ≠ q j} := isOpen_ne_fun (continuous_apply i) (continuous_apply j)
      filter_upwards [h1.mem_nhds (fun h => hij (hinj h))] with q hq _
      exact hq
  obtain ⟨δ, hδ, hn⟩ := Metric.eventually_nhds_iff.1 hn
  refine ⟨hp, min ε δ, lt_min hε hδ, fun q hq hqp => ?_⟩
  have hqi := hn ((dist_pi_lt_iff hδ).2 fun i => (hqp i).trans_le (min_le_right _ _))
  obtain ⟨f, s, hs, hf, himg⟩ := h q hq fun i => (hqp i).trans_le (min_le_left _ _)
  have hσ : ∀ i, ∃ j, p j = f (q i) := fun i => by
    have : f (q i) ∈ univ.image p := himg ▸ mem_image_of_mem f (mem_image_of_mem q (mem_univ i))
    simpa using this
  choose σ hσ using hσ
  have hσi : Function.Injective σ := by
    intro i j hij
    by_contra hne
    have h1 : dist (f (q i)) (f (q j)) = 0 := by rw [← hσ, ← hσ, hij, dist_self]
    rw [hf] at h1
    exact hqi i j hne (dist_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hs.ne'))
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi), Similar.symm ?_⟩
  refine similar_iff_exists_pos_dist_eq.2 ⟨s, hs, fun i j => ?_⟩
  simp only [Function.comp_apply, Equiv.ofBijective_apply, hσ, hf]

/-- The sum of all squared distances. -/
def total (p : Fin n → ℝ³) : ℝ := ∑ i, ∑ j, sq p i j

theorem sq_nonneg' (p : Fin n → ℝ³) (i j : Fin n) : 0 ≤ sq p i j := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The points of a nopert do not all coincide. -/
theorem total_pos {p : Fin n → ℝ³} (h : SpansNopert p) : 0 < total p := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg' p i j) fun h0 =>
    ((spansNopert_iff p).1 h).1 ?_
  have h1 : ∀ i j, p i = p j := by
    intro i j
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg' p i j).1 h0.symm i
      (mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg' p i j).1 h2 j (mem_univ _)
    rw [sq, ← dist_sq] at h3
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  exact (coplanar_iff p).2 ⟨EuclideanSpace.single 0 1, ⟨0, by simp⟩, fun i j => by simp [h1 i j]⟩

/-- The squared distances divided by their sum. -/
noncomputable def shape (p : Fin n → ℝ³) : Fin n × Fin n → ℝ := fun a => sq p a.1 a.2 / total p

/-- The shape determines the points up to similarity. -/
theorem similar_of_shape_eq {p q : Fin n → ℝ³} (hp : 0 < total p) (hq : 0 < total q) (h : shape p = shape q) :
    Similar p q := by
  refine (similar_iff p q).2 ⟨√(total p / total q), Real.sqrt_pos.2 (by positivity), fun i j => ?_⟩
  have := congrFun h (i, j)
  simp only [shape] at this
  rw [Real.sq_sqrt (by positivity)]
  field_simp at this ⊢
  linarith

theorem shape_eq_of_similar {p q : Fin n → ℝ³} (h : Similar p q) : shape p = shape q := by
  obtain ⟨r, hr, h⟩ := (similar_iff p q).1 h
  have ht : total p = r ^ 2 * total q := by simp [total, h, Finset.mul_sum]
  funext a
  rw [shape, shape, h, ht, mul_div_mul_left _ _ (by positivity)]

/-- The isolated noperts have at most countably many shapes. -/
theorem countable_shapes (n : ℕ) : (shape '' {p : Fin n → ℝ³ | IsIsolatedNopert p}).Countable := by
  classical
  let I := {p : Fin n → ℝ³ // IsIsolatedNopert p}
  have hU : ∀ p : I, ∃ U ∈ TopologicalSpace.countableBasis (Fin n → ℝ³), p.1 ∈ U ∧
      ∀ q ∈ U, SpansNopert q → ∃ σ : Equiv.Perm (Fin n), Similar q (p.1 ∘ σ) := by
    rintro ⟨p, hp, ε, hε, h⟩
    obtain ⟨U, hU, hpU, hs⟩ := (TopologicalSpace.isBasis_countableBasis (Fin n → ℝ³)).mem_nhds_iff.1
      (Metric.ball_mem_nhds p hε)
    exact ⟨U, hU, hpU, fun q hq hn => h q hn fun i => (dist_le_pi_dist q p i).trans_lt (hs hq)⟩
  choose U hUB hpU hs using hU
  have hr : (Set.range U).Countable :=
    (TopologicalSpace.countable_countableBasis _).mono (Set.range_subset_iff.2 hUB)
  have hc : ∀ V : Set.range U, ∃ p : I, U p = V := fun V => V.2
  choose rep hrep using hc
  have : Countable (Set.range U) := hr.to_subtype
  refine (Set.countable_range fun a : Set.range U × Equiv.Perm (Fin n) => shape ((rep a.1).1 ∘ a.2)).mono ?_
  rintro _ ⟨p, hp, rfl⟩
  let P : I := ⟨p, hp⟩
  obtain ⟨σ, hσ⟩ := hs (rep ⟨U P, P, rfl⟩) p (by rw [hrep]; exact hpU P) hp.1
  exact ⟨(⟨U P, P, rfl⟩, σ), (shape_eq_of_similar hσ).symm⟩

/-- Representatives for the shapes. -/
theorem exists_representatives (n : ℕ) : ∃ C : Set (Fin n → ℝ³), Set.InjOn shape C ∧
    shape '' C = shape '' {p : Fin n → ℝ³ | IsIsolatedNopert p} ∧ (∀ c ∈ C, IsIsolatedNopert c) ∧
    ∀ p, IsIsolatedNopert p → ∃ c ∈ C, Similar p c := by
  obtain ⟨C, hC, hb⟩ := (Set.surjOn_image shape {p : Fin n → ℝ³ | IsIsolatedNopert p}).exists_bijOn_subset
  refine ⟨C, hb.injOn, hb.image_eq, fun c hc => hC hc, fun p hp => ?_⟩
  obtain ⟨c, hc, h⟩ := hb.surjOn ⟨p, hp, rfl⟩
  exact ⟨c, hc, similar_of_shape_eq (total_pos hp.1) (total_pos (hC hc).1) h.symm⟩

theorem finite_shapes {S : ∀ m : ℕ, Set (Fin m → ℝ) → Prop} (hS : TameFamily S) (n : ℕ) :
    (shape '' {p : Fin n → ℝ³ | IsIsolatedNopert p}).Finite := by
  have h1 : ∀ a : Fin n × Fin n, ((fun s => s a) '' (shape '' {p : Fin n → ℝ³ | IsIsolatedNopert p})).Finite := by
    intro a
    refine finite_of_dfn hS ?_ ((countable_shapes n).image _)
    have h : Dfn S fun t : ℝ => ∃ p : Fin n → ℝ³, IsIsolatedNopert p ∧ t * total p = sq p a.1 a.2 := by
      refine Dfn.ex hS (.and hS (dfn_isIsolatedNopert hS polyPts_snd) (.eq hS (.mul ?_ ?_) (poly_sq polyPts_snd _ _)))
      · exact .lin ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      · exact .sum _ fun i => .sum _ fun j => poly_sq polyPts_snd i j
    refine h.congr fun t => ?_
    simp only [Set.mem_image, Set.mem_ofPred_eq, exists_exists_and_eq_and]
    refine exists_congr fun p => and_congr_right fun hp => ?_
    rw [shape, div_eq_iff (total_pos hp.1).ne', eq_comm]
  refine (Set.Finite.pi' h1).subset fun s hs a => ⟨s, hs, rfl⟩

end SingularNoperts

open SingularNoperts

theorem countablyManyIsolatedNoperts : CountablyManyIsolatedNoperts := fun n => by
  obtain ⟨C, hi, he, h⟩ := exists_representatives n
  exact ⟨C, Set.countable_of_injective_of_countable_image hi (he ▸ countable_shapes n), h⟩

theorem finitelyManyIsolatedNoperts : FinitelyManyIsolatedNoperts := fun n => by
  obtain ⟨C, hi, he, h⟩ := exists_representatives n
  exact ⟨C, Set.Finite.of_finite_image (he ▸ finite_shapes tameFamily_isSemialgebraic n) hi, h⟩

end MinimalityExtra
