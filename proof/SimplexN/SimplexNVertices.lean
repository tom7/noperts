module

public import Simplex5.Simplex5Gaps

/-!
# The vertices of the simplex

The solid in ℝᵏ⁺⁵ has the six vertices of the 5D nopert `Simplex5.vertices`, the *old*
ones, and `k` *new* ones. The new coordinates come first and the five old ones last.
Outer labels are `Label k`, the six old labels and the `k` new ones. Inner labels
are only the six old ones, since the proof does not use the other inner vertices.

All later statements about the outer vertices use only the table `dist_vertex` of
squared distances: 3 for two vertices of the same old triangle, and 99/49 for any
other pair. The coordinates `extra` of the new vertices are chosen to achieve this.
-/

@[expose] public section

namespace SimplexN

open Simplex5 (Same)

local notation "E" n => EuclideanSpace ℝ (Fin n)

variable {k : ℕ}

/-! ## Vertices -/

/-- The point with the new coordinates `y` and the old coordinates `x`. -/
noncomputable def pt (y : Fin k → ℝ) (x : E 5) : E (k + 5) :=
  WithLp.toLp 2 (Fin.append y x.ofLp)

/-- `pt` as a linear map. -/
noncomputable def ptL : ((Fin k → ℝ) × E 5) →ₗ[ℝ] E (k + 5) where
  toFun z := pt z.1 z.2
  map_add' a b := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [pt]
  map_smul' c a := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [pt]

theorem pt_sub (y y' : Fin k → ℝ) (x x' : E 5) : pt y x - pt y' x' = pt (y - y') (x - x') :=
  (map_sub ptL (y, x) (y', x')).symm

theorem norm_pt (y : Fin k → ℝ) (x : E 5) : ‖pt y x‖ ^ 2 = ∑ i, y i ^ 2 + ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  simp [pt]

/-- The new coordinates of the new vertices. -/
noncomputable def extra (i j : Fin k) : ℝ :=
  ((if i = j then √198 else 0) + 1 / (√(198 + k) + √198)) / 14

/-- The labels of the vertices. -/
abbrev Label (k : ℕ) := Fin 6 ⊕ Fin k

noncomputable def vertex : Label k → E (k + 5)
  | .inl i => pt 0 (Simplex5.vertex i)
  | .inr i => pt (extra i) 0

open Classical in
/-- The vertices of the simplex in ℝᵏ⁺⁵. -/
noncomputable def solid (k : ℕ) : Finset (E (k + 5)) := Finset.univ.image vertex

theorem coe_solid : (solid k : Set (E (k + 5))) = Set.range vertex := by
  simp [solid]

/-! ## Classes -/

/-- The classes are the two old triangles, and every new label on its own. -/
def ClassEq : Label k → Label k → Prop
  | .inl i, .inl j => Same i j
  | .inr i, .inr j => i = j
  | _, _ => False

instance (a b : Label k) : Decidable (ClassEq a b) := by
  unfold ClassEq
  split <;> infer_instance

theorem ClassEq.refl (a : Label k) : ClassEq a a := by
  rcases a with i | i
  · exact Iff.rfl
  · exact Eq.refl i

theorem ClassEq.symm {a b : Label k} (h : ClassEq a b) : ClassEq b a := by
  rcases a with i | i <;> rcases b with j | j
  exacts [Same.symm h, h, h, Eq.symm h]

theorem ClassEq.trans {a b c : Label k} (h : ClassEq a b) (g : ClassEq b c) : ClassEq a c := by
  rcases a with i | i <;> rcases b with j | j <;> rcases c with l | l <;>
    first | exact h.elim | exact g.elim | exact Same.trans h g | exact Eq.trans h g

theorem ne_of_not_class {a b : Label k} (h : ¬ ClassEq a b) : a ≠ b := fun e => h (e ▸ .refl a)

/-- Two labels of one class are in an old triangle. -/
theorem exists_inl {a b : Label k} (ne : a ≠ b) (h : ClassEq a b) :
    ∃ i j : Fin 6, a = .inl i ∧ b = .inl j ∧ i ≠ j ∧ Same i j := by
  rcases a with i | i <;> rcases b with j | j
  · exact ⟨i, j, rfl, rfl, fun e => ne (e ▸ rfl), h⟩
  · exact h.elim
  · exact h.elim
  · exact (ne (congrArg _ h)).elim

/-! ## The table of distances -/

/-- The squared distance of two vertices, times 49. -/
def len (a b : Label k) : ℕ := if a = b then 0 else if ClassEq a b then 147 else 99

theorem len_self (a : Label k) : len a a = 0 := ite_eq_left rfl

theorem len_same {a b : Label k} (ne : a ≠ b) (h : ClassEq a b) : len a b = 147 := by
  rw [len, ite_eq_right ne, ite_eq_left h]

theorem len_opposite {a b : Label k} (h : ¬ ClassEq a b) : len a b = 99 := by
  rw [len, ite_eq_right (ne_of_not_class h), ite_eq_right h]

theorem len_comm (a b : Label k) : len a b = len b a := by
  by_cases e : a = b
  · rw [e]
  by_cases h : ClassEq a b
  · rw [len_same e h, len_same (Ne.symm e) h.symm]
  · rw [len_opposite h, len_opposite fun g => h g.symm]

theorem len_le (a b : Label k) : len a b ≤ 147 := by
  unfold len
  split_ifs <;> norm_num

theorem le_len {a b : Label k} (ne : a ≠ b) : 99 ≤ len a b := by
  rw [len, ite_eq_right ne]
  split_ifs <;> norm_num

/-! ## Rows of weights -/

/-- The weights of a convex combination of the outer vertices. -/
structure Row (w : Label k → ℝ) : Prop where
  nonneg : ∀ d, 0 ≤ w d
  tot : ∑ d, w d = 1

theorem Row.le_one {w : Label k → ℝ} (h : Row w) (i : Label k) : w i ≤ 1 :=
  h.tot ▸ Finset.single_le_sum (fun d _ => h.nonneg d) (Finset.mem_univ i)

/-- The convex combination of the outer vertices. -/
noncomputable def mean (w : Label k → ℝ) : E (k + 5) := ∑ d, w d • vertex d

open Simplex5 (height)
open scoped Matrix

/-- What the rest of the proof uses of a passage: the weights `w i` of the
lifts of the six old inner vertices, and a unit vector `u` of ℝ⁵ such that edges
and segments which are nearly horizontal are hardly longer than their lifts. -/
structure Coupling (k : ℕ) where
  w : Fin 6 → Label k → ℝ
  u : Fin 5 → ℝ
  unit : u ⬝ᵥ u = 1
  pos : ∀ i j, 0 < w i j
  tot : ∀ i, ∑ j, w i j = 1
  edge_le : ∀ i j, ‖Simplex5.vertex i - Simplex5.vertex j‖ ^ 2 - (height u i - height u j) ^ 2 ≤
    ‖mean (w i) - mean (w j)‖ ^ 2
  segment_le : ∀ (i j l : Fin 6) (t : ℝ), height u i = (1 - t) * height u j + t * height u l →
    ‖Simplex5.vertex i - (1 - t) • Simplex5.vertex j - t • Simplex5.vertex l‖ ^ 2 ≤
      ‖mean (w i) - (1 - t) • mean (w j) - t • mean (w l)‖ ^ 2

theorem Coupling.row (K : Coupling k) (i : Fin 6) : Row (K.w i) :=
  ⟨fun j => (K.pos i j).le, K.tot i⟩

end SimplexN
