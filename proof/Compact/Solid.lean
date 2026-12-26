module

public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Solids with integer vertices

A `Solid` is a list of integer points that aren't in a plane; the polyhedron is their convex hull.
`Solid.cyc` is the same solid with shifted coordinates; solids without symmetries need it for the three view charts (`Solid.chart`).

A solid with irrational vertices is between several integer solids: there are other lists with the same vertices at other places (`Solid.more`), and the vertices of the true
solid are combinations of them (`Solid.Between` in `Defs.lean`). The checker tests a leaf on each list.
-/

namespace Compact

/-- An integer point. -/
abbrev Pt := Int × Int × Int

/-- Coordinate `i` of a point. -/
def coord (i : Nat) (v : Pt) : Int := match i with | 0 => v.1 | 1 => v.2.1 | _ => v.2.2

/-- Six times the volume of the tetrahedron `a b c d`, with a sign. -/
def det (a b c d : Pt) : Int :=
  (b.1 - a.1) * ((c.2.1 - a.2.1) * (d.2.2 - a.2.2) - (c.2.2 - a.2.2) * (d.2.1 - a.2.1)) -
    (b.2.1 - a.2.1) * ((c.1 - a.1) * (d.2.2 - a.2.2) - (c.2.2 - a.2.2) * (d.1 - a.1)) +
    (b.2.2 - a.2.2) * ((c.1 - a.1) * (d.2.1 - a.2.1) - (c.2.1 - a.2.1) * (d.1 - a.1))

/-- A list of points, with a bound for the coordinates. -/
structure Points where
  /-- The points. -/
  pts : List Pt
  /-- A bound for the coordinates. -/
  m : Nat

/-- The bound is correct. -/
def Points.Small (Q : Points) : Prop := ∀ v ∈ Q.pts, v.1.natAbs ≤ Q.m ∧ v.2.1.natAbs ≤ Q.m ∧ v.2.2.natAbs ≤ Q.m

instance (Q : Points) : Decidable Q.Small := by unfold Points.Small; infer_instance

/-- A solid with integer vertices. -/
structure Solid extends Points where
  size : toPoints.Small
  /-- The unit of the multipliers for the cell. It is larger than 1 if the coordinates are large. -/
  unit : Nat := 1
  /-- All numbers of the checker are less than `2 ^ top`. A digit is a number with one more binary digit, for the sign (`Kernel.Lane`). -/
  top : Nat := 111
  /-- The form is at most `2 ^ 74` times the largest coordinate times the largest entry of a contact, which has 16 binary digits; the multipliers contribute at most `2 ^ 90` units. -/
  hm : 2 ^ 90 * (m + unit) < 2 ^ top
  /-- In a certificate the vertices of a leaf are given by their numbers, not by a binary digit for each vertex. This is shorter if there are many vertices. -/
  listed : Bool := false
  /-- Other lists of the vertices. -/
  more : List (List Pt) := []
  hmore : ∀ l ∈ more, l.length = pts.length ∧ (⟨l, m⟩ : Points).Small := by decide
  /-- The points aren't in a plane. -/
  solid : ∃ a ∈ pts, ∃ b ∈ pts, ∃ c ∈ pts, ∃ d ∈ pts, det a b c d ≠ 0

/-- The entry `j` of a list; the last one, if the list is shorter. -/
def pick : List Pt → Nat → Pt
  | [], _ => (0, 0, 0)
  | [v], _ => v
  | v :: _ :: _, 0 => v
  | _ :: w :: l, .succ j => pick (w :: l) j

/-- The number of binary digits for the number of a vertex. -/
def Points.bits (Q : Points) : Nat := Nat.succ (Nat.log2 (Nat.sub Q.pts.length 1))

/-- The point with shifted coordinates. -/
def cyc (v : Pt) : Pt := (v.2.1, v.2.2, v.1)

/-- The solid with shifted coordinates. -/
def Solid.cyc (P : Solid) : Solid where
  pts := P.pts.map Compact.cyc
  m := P.m
  size v hv := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact ⟨(P.size w hw).2.1, (P.size w hw).2.2, (P.size w hw).1⟩
  unit := P.unit
  top := P.top
  hm := P.hm
  listed := P.listed
  more := P.more.map (·.map Compact.cyc)
  hmore l hl := by
    obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hl
    refine ⟨by rw [List.length_map, List.length_map, (P.hmore l hl').1], fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact ⟨((P.hmore l hl').2 w hw).2.1, ((P.hmore l hl').2 w hw).2.2, ((P.hmore l hl').2 w hw).1⟩
  solid := by
    obtain ⟨a, ha, b, hb, c, hc, d, hd, h⟩ := P.solid
    refine ⟨_, List.mem_map_of_mem ha, _, List.mem_map_of_mem hb, _, List.mem_map_of_mem hc, _, List.mem_map_of_mem hd, fun h0 => h (h0 ▸ ?_)⟩
    simp only [det, Compact.cyc, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
    omega

/-- The solid in the view chart `i`: with the coordinates shifted `i` times. -/
def Solid.chart (P : Solid) : Nat → Solid
  | 0 => P
  | i + 1 => (P.chart i).cyc

theorem pick_mem : ∀ {l : List Pt} (j : Nat), l ≠ [] → pick l j ∈ l
  | [], _, h => absurd rfl h
  | [_], _, _ => List.mem_singleton.mpr rfl
  | _ :: _ :: _, 0, _ => List.mem_cons_self
  | _ :: _ :: _, .succ j, _ => List.mem_cons_of_mem _ (pick_mem j (List.cons_ne_nil _ _))

/-- Four entries of the list that aren't in a plane, for `Solid.solid`. -/
theorem exists_det_ne {l : List Pt} (i j k m : Nat) (h : det (pick l i) (pick l j) (pick l k) (pick l m) ≠ 0) : ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l, ∃ d ∈ l, det a b c d ≠ 0 := by
  have hl : l ≠ [] := fun e => h (by subst e; rfl)
  exact ⟨_, pick_mem i hl, _, pick_mem j hl, _, pick_mem k hl, _, pick_mem m hl, h⟩

theorem pick_eq : ∀ {l : List Pt} (j : Nat) (h : l ≠ []),
    pick l j = l[min j (l.length - 1)]'(Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (List.length_pos_iff.mpr h) Nat.one_pos))
  | [], _, h => absurd rfl h
  | [_], _, _ => by simp [pick]
  | _ :: _ :: _, 0, _ => by simp [pick]
  | v :: w :: l, .succ j, _ => by
    show pick (w :: l) j = _
    rw [pick_eq j (List.cons_ne_nil _ _)]
    have e : min (j + 1) ((v :: w :: l).length - 1) = min j ((w :: l).length - 1) + 1 := by simp only [List.length_cons]; omega
    simp only [Nat.succ_eq_add_one, e, List.getElem_cons_succ]

theorem pick_of_drop : ∀ {l : List Pt} {i : Nat} {v : Pt} {l' : List Pt}, l.drop i = v :: l' → pick l i = v ∧ l.drop (i + 1) = l'
  | [], _, _, _, h => by simp at h
  | [_], 0, _, _, h => by simpa [pick] using h
  | _ :: _ :: _, 0, _, _, h => by simpa [pick] using h
  | [_], i + 1, _, _, h => by simp at h
  | _ :: w :: l, i + 1, _, _, h => pick_of_drop (l := w :: l) (by simpa using h)

theorem exists_pick : ∀ {l : List Pt} {v : Pt}, v ∈ l → ∃ j < l.length, pick l j = v
  | [w], v, h => ⟨0, Nat.one_pos, (List.mem_singleton.mp h).symm⟩
  | w :: w' :: l, v, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, Nat.succ_pos _, rfl⟩
    · obtain ⟨j, hj, e⟩ := exists_pick h
      exact ⟨j + 1, Nat.succ_lt_succ hj, e⟩

namespace Points
variable {Q : Points}

theorem length_le : Q.pts.length ≤ 2 ^ Q.bits := by
  have h := Nat.lt_log2_self (n := Q.pts.length - 1)
  show Q.pts.length ≤ 2 ^ (Nat.log2 (Q.pts.length - 1) + 1)
  omega

theorem Small.coord_le (hQ : Q.Small) {v : Pt} (h : v ∈ Q.pts) (i : Nat) : (coord i v).natAbs ≤ Q.m := by
  obtain ⟨h0, h1, h2⟩ := hQ v h
  unfold coord; split <;> assumption

end Points

namespace Solid
variable (P : Solid)

theorem pts_ne : P.pts ≠ [] := by
  obtain ⟨a, ha, -⟩ := P.solid
  exact List.ne_nil_of_mem ha

theorem m_pos : 0 < P.m := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, h⟩ := P.solid
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have z : ∀ {v}, v ∈ P.pts → v = (0, 0, 0) := fun {v} hv => by
    obtain ⟨h1, h2, h3⟩ := P.size v hv
    exact Prod.ext (show v.1 = 0 by omega) (Prod.ext (show v.2.1 = 0 by omega) (show v.2.2 = 0 by omega))
  rw [z ha, z hb, z hc, z hd] at h
  exact h (by decide)

/-- All lists of the vertices. -/
def lists : List (List Pt) := P.pts :: P.more

theorem lists_ok {l : List Pt} (h : l ∈ P.lists) : l.length = P.pts.length ∧ (⟨l, P.m⟩ : Points).Small := by
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨rfl, P.size⟩
  · exact P.hmore l h

theorem lists_ne {l : List Pt} (h : l ∈ P.lists) : l ≠ [] := fun h0 => by
  have := (P.lists_ok h).1
  rw [h0] at this
  exact P.pts_ne (List.length_eq_zero_iff.mp this.symm)

end Solid

end Compact

end
