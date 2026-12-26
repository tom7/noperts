module

public import CompactDeltoidalHexecontahedron.Golden
public import CompactDeltoidalHexecontahedron.Solid
public import DeltoidalHexecontahedron.Definition

@[expose] public section

/-!
# The exact deltoidal hexecontahedron

The vertices `points` of `Frame.lean` are a positive combination of the two lists of the cover (`between`), they have the symmetries of the icosahedron (`isIcosahedral`), and they are
McCooey's points times a number, in a mirror (`mem_verts`).
-/

namespace CompactDeltoidalHexecontahedron

open Compact Compact.Field DeltoidalHexecontahedron.DH
open scoped Matrix

local notation "φ" => Compact.golden

/-- The vertices, with the indices of `solid`. -/
noncomputable def V (j : Fin solid.pts.length) : Fin 3 → ℝ := vert (j.cast (by decide +kernel))

/-! ### The lists -/

/-- List `k` has fractions of Fibonacci numbers instead of `φ`. -/
def round (k : Fin 2) (x : Gold) : ℤ := match k with
  | 0 => 34 * (2584 * x.a + 4181 * x.b)
  | 1 => 21 * (4181 * x.a + 6765 * x.b)

theorem lists_eq : ∀ k : Fin 2, ∀ j : Fin 62, pick (solid.lists.getD k []) j = (let v := ofPt (points.getD j default); (round k v.1, round k v.2.1, round k v.2.2)) := by decide +kernel

noncomputable def weight (k : Fin 2) : ℝ := match k with
  | 0 => (4181 * φ - 6765) / 34
  | 1 => (4181 - 2584 * φ) / 21

theorem weight_pos (k : Fin 2) : 0 < weight k := by
  have s := golden_sq
  have p := golden_pos
  fin_cases k
  · show 0 < (4181 * φ - 6765) / 34
    have : 0 < 4181 * φ - 6765 := by nlinarith
    positivity
  · show 0 < (4181 - 2584 * φ) / 21
    have : 0 < 4181 - 2584 * φ := by nlinarith
    positivity

theorem weight_sum (x : Gold) : x.val = ∑ k, weight k * (round k x : ℝ) := by
  simp only [Fin.sum_univ_two, weight, round, Gold.val]
  push_cast; ring

theorem getD_eq {α : Type*} (l : List α) (d : α) {j : ℕ} (h : j < l.length) : l.getD j d = l[j] := by simp [h]

/-- The vertices are a positive combination of the lists. -/
theorem between : solid.Between V := by
  refine ⟨weight, fun k => (weight_pos k).le, Finset.sum_pos (fun k _ => weight_pos k) ⟨(0 : Fin 2), Finset.mem_univ _⟩, fun j => ?_⟩
  have hj : (j : ℕ) < points.length := (j.cast (by decide +kernel : solid.pts.length = points.length)).2
  have e : V j = (ofPt (points.getD j default)).val := by
    rw [val_ofPt (points_short _ (by rw [getD_eq _ _ hj]; exact List.getElem_mem _)), getD_eq _ _ hj]; rfl
  have l : ∀ k : Fin 2, pick (solid.lists[k]'k.2) j = _ := fun k => (congrArg (pick · j) (getD_eq solid.lists [] k.2).symm).trans (lists_eq k ⟨j, j.2⟩)
  rw [e]
  funext i
  rw [Finset.sum_apply]
  have h := fun x => weight_sum x
  fin_cases i
  · refine (h _).trans (Finset.sum_congr rfl fun k _ => ?_); show _ = weight k * vec (pick (solid.lists[k]'k.2) j) 0; rw [l]; rfl
  · refine (h _).trans (Finset.sum_congr rfl fun k _ => ?_); show _ = weight k * vec (pick (solid.lists[k]'k.2) j) 1; rw [l]; rfl
  · refine (h _).trans (Finset.sum_congr rfl fun k _ => ?_); show _ = weight k * vec (pick (solid.lists[k]'k.2) j) 2; rw [l]; rfl

/-! ### The symmetries -/

def fifth : Move where
  m := ((⟨-1, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 1⟩), (⟨-1, 0⟩, ⟨-1, 1⟩, ⟨0, 1⟩))
  e := 1
  unit := rfl

def third : Move where
  m := ((⟨0, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩), (⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩))
  e := 1
  unit := rfl

def opposite : Move where
  m := ((⟨-2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨-2, 0⟩, ⟨0, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩))
  e := -1
  unit := rfl

theorem fifth_mat : fifth.mat = fifthTurn := by
  rw [fifthTurn_eq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [fifth, Move.mat, Vec.val, Gold.val] <;> ring

theorem third_mat : third.mat = thirdTurn := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [third, Move.mat, Vec.val, Gold.val, thirdTurn]

theorem opposite_mat : opposite.mat = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [opposite, Move.mat, Vec.val, Gold.val]

theorem isIcosahedral : (Icosahedral (symmetries V) ∧ ¬ Coplanar ℝ (verts V : Set ℝ³)) ∧ -1 ∈ symmetries V := by
  have c : ∀ (g : Move) j, ∃ j', g.mat *ᵥ V j = V j' := fun g j => by
    obtain ⟨i, hi⟩ := g.mat_verts.2 (j.cast (by decide +kernel))
    exact ⟨i.cast (by decide +kernel), hi.symm⟩
  have v6 : V ⟨6, by decide +kernel⟩ = ![-6 + 6 * φ, 0, 6 * φ] := by
    show Pt.val φ ((-6, 6, 0), (0, 0, 0), (0, 6, 0)) = _
    funext i; fin_cases i <;> simp [Pt.val, Elt.val]
  have p := golden_one_lt
  refine ⟨icosahedral_symmetries (fifth_mat ▸ c fifth) (third_mat ▸ c third) (j := ⟨6, by decide +kernel⟩) ?_ ?_, by simp, opposite_mat ▸ c opposite⟩
  · rw [v6]; simp; linarith
  · rw [v6]; simp; linarith

/-! ### McCooey's points -/

/-- 132 times McCooey's generating points. -/
def gens : Fin 5 → Fin 3 → Gold :=
  ![![⟨0, 0⟩, ⟨0, 0⟩, ⟨-132, 264⟩], ![⟨0, 0⟩, ⟨84, 12⟩, ⟨96, 108⟩], ![⟨88, 44⟩, ⟨0, 0⟩, ⟨44, 132⟩], ![⟨198, -66⟩, ⟨-66, 132⟩, ⟨132, 66⟩], ![⟨12, 96⟩, ⟨12, 96⟩, ⟨12, 96⟩]]

/-- 660 times the point of `points` that belongs to McCooey's point. The mirror changes the order of the coordinates. -/
def mcCoord (g : Fin 5) (s : Fin 8) (k i : Fin 3) : Gold := ⟨-54, 48⟩ * ((if signOf s (k - i) then -1 else 1 : ℤ) * gens g (k - i))

/-- The two points belong together. -/
def Same (p : Field.Pt) (g : Fin 5) (s : Fin 8) (k : Fin 3) : Prop :=
  (660 : ℤ) * (ofPt p).1 = mcCoord g s k 0 ∧ (660 : ℤ) * (ofPt p).2.1 = mcCoord g s k 1 ∧ (660 : ℤ) * (ofPt p).2.2 = mcCoord g s k 2

instance (p g s k) : Decidable (Same p g s k) := by unfold Same; infer_instance

theorem same : (∀ g s k, ∃ p ∈ points, Same p g s k) ∧ ∀ p ∈ points, ∃ g s k, Same p g s k := by constructor <;> decide +kernel

/-- The mirror that exchanges `y` and `z`. -/
def swap : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

/-- The factor between `points` and McCooey's points. -/
noncomputable def factor : ℝ := (48 * φ - 54) / 5

theorem factor_pos : 0 < factor := by have := golden_lower; unfold factor; linarith

theorem val_gens (g : Fin 5) (i : Fin 3) : (gens g i).val = 132 * mcGen g i := by
  have h : √5 = 2 * φ - 1 := by unfold Compact.golden; ring
  fin_cases g <;> fin_cases i <;> simp [gens, Gold.val, mcGen, C0, C1, C2, C3, C4, C5, C6, C7, C8, h] <;> ring

theorem Same.eq {p : Field.Pt} (hp : p ∈ points) {g s k} (h : Same p g s k) : WithLp.toLp 2 (Pt.val φ p) = factor • swap.toEuclideanLin (mcPoint g s k) := by
  have c : ∀ {x : Gold} {i}, (660 : ℤ) * x = mcCoord g s k i → x.val = factor * mcPoint g s k (-i) := fun {x i} h => by
    have h := congrArg Gold.val h
    have e : ∀ b : Bool, (((if b then -1 else 1 : ℤ) : Gold)).val = if b then (-1 : ℝ) else 1 := fun b => by cases b <;> simp [Gold.val]
    simp only [mcCoord, Gold.val_mul, val_gens, e, Gold.val_mk] at h
    push_cast at h
    simp only [factor, mcPoint, neg_add_eq_sub]
    linear_combination (1 / 660) * h
  obtain ⟨h0, h1, h2⟩ := h
  rw [← val_ofPt (points_short p hp)]
  ext i
  fin_cases i
  · refine (c h0).trans ?_; simp [swap, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
  · refine (c h1).trans ?_; simp [swap, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]; exact .inl rfl
  · refine (c h2).trans ?_; simp [swap, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]; exact .inl rfl

/-- The vertices are McCooey's points in a mirror, times a number. -/
theorem mem_verts {x : ℝ³} : x ∈ verts V ↔ ∃ y ∈ deltoidalHexecontahedron, factor • swap.toEuclideanLin y = x := by
  simp only [verts, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    have hp : points[(j.cast (by decide +kernel) : Fin points.length)] ∈ points := List.getElem_mem _
    obtain ⟨g, s, k, h⟩ := same.2 _ hp
    exact ⟨_, ⟨g, s, k, rfl⟩, (h.eq hp).symm⟩
  · rintro ⟨_, ⟨g, s, k, rfl⟩, rfl⟩
    obtain ⟨p, hp, h⟩ := same.1 g s k
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hp
    exact ⟨j.cast (by decide +kernel), by rw [← h.eq hp, ← hj]; rfl⟩

end CompactDeltoidalHexecontahedron

end
