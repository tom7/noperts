module

public import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Solids with integer vertices

A `Solid` is a list of integer points that aren't in a plane; the polyhedron is their convex hull.
`Solid.cyc` is the same solid with shifted coordinates; solids without symmetries need it for the three view charts (`Solid.chart`).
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

/-- A solid with integer vertices. -/
structure Solid where
  /-- The vertices. -/
  pts : List Pt
  /-- A bound for the coordinates. -/
  m : Nat
  size : ∀ v ∈ pts, v.1.natAbs ≤ m ∧ v.2.1.natAbs ≤ m ∧ v.2.2.natAbs ≤ m
  /-- The unit of the multipliers for the cell. It is larger than 1 if the coordinates are large. -/
  unit : Nat := 1
  /-- All numbers of the checker are less than `2 ^ top`. A digit is a number with one more binary digit, for the sign (`Kernel.Lane`). -/
  top : Nat := 111
  /-- The form is at most `2 ^ 74` times the largest coordinate times the largest entry of a contact, which has 16 binary digits; the multipliers contribute at most `2 ^ 83` units. -/
  hm : 2 ^ (74 + 16) * m + 2 ^ 83 * unit < 2 ^ top
  /-- The points aren't in a plane. -/
  solid : ∃ a ∈ pts, ∃ b ∈ pts, ∃ c ∈ pts, ∃ d ∈ pts, det a b c d ≠ 0

/-- The entry `j` of a list; the last one, if the list is shorter. -/
def pick : List Pt → Nat → Pt
  | [], _ => (0, 0, 0)
  | [v], _ => v
  | v :: _ :: _, 0 => v
  | _ :: w :: l, .succ j => pick (w :: l) j

/-- The number of binary digits for the number of a vertex. -/
def Solid.bits (P : Solid) : Nat := Nat.succ (Nat.log2 (Nat.sub P.pts.length 1))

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

theorem exists_pick : ∀ {l : List Pt} {v : Pt}, v ∈ l → ∃ j < l.length, pick l j = v
  | [w], v, h => ⟨0, Nat.one_pos, (List.mem_singleton.mp h).symm⟩
  | w :: w' :: l, v, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, Nat.succ_pos _, rfl⟩
    · obtain ⟨j, hj, e⟩ := exists_pick h
      exact ⟨j + 1, Nat.succ_lt_succ hj, e⟩

namespace Solid
variable (P : Solid)

theorem pts_ne : P.pts ≠ [] := by
  obtain ⟨a, ha, -⟩ := P.solid
  exact List.ne_nil_of_mem ha

theorem length_le : P.pts.length ≤ 2 ^ P.bits := by
  have h := Nat.lt_log2_self (n := P.pts.length - 1)
  show P.pts.length ≤ 2 ^ (Nat.log2 (P.pts.length - 1) + 1)
  omega

theorem m_pos : 0 < P.m := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, h⟩ := P.solid
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have z : ∀ {v}, v ∈ P.pts → v = (0, 0, 0) := fun {v} hv => by
    obtain ⟨h1, h2, h3⟩ := P.size v hv
    exact Prod.ext (show v.1 = 0 by omega) (Prod.ext (show v.2.1 = 0 by omega) (show v.2.2 = 0 by omega))
  rw [z ha, z hb, z hc, z hd] at h
  exact h (by decide)

theorem coord_le {v : Pt} (h : v ∈ P.pts) (i : Nat) : (coord i v).natAbs ≤ P.m := by
  obtain ⟨h0, h1, h2⟩ := P.size v h
  unfold coord; split <;> assumption

end Solid

end Compact

end
