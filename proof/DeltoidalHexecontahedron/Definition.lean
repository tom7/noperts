module

public import Nopert

@[expose] public section

/-!
# The deltoidal hexecontahedron

`deltoidalHexecontahedron` is David McCooey's vertex set: the cyclic permutations, with all sign changes, of five generating points with coordinates in ℚ(√5) (62 points). A polyhedron is
*a* deltoidal hexecontahedron (`IsDeltoidalHexecontahedron`) when its vertices are the image of that set under a similarity (an orthogonal map, possibly a reflection, a positive scaling
and a translation).
-/

namespace DeltoidalHexecontahedron.DH

noncomputable def C0 : ℝ := (5 - √5) / 4
noncomputable def C1 : ℝ := (15 + √5) / 22
noncomputable def C2 : ℝ := √5 / 2
noncomputable def C3 : ℝ := (5 + √5) / 6
noncomputable def C4 : ℝ := (5 + 4 * √5) / 11
noncomputable def C5 : ℝ := (5 + √5) / 4
noncomputable def C6 : ℝ := (5 + 3 * √5) / 6
noncomputable def C7 : ℝ := (25 + 9 * √5) / 22
noncomputable def C8 : ℝ := √5

/-- McCooey's five generating points. -/
noncomputable def mcGen : Fin 5 → Fin 3 → ℝ :=
  ![![0, 0, C8], ![0, C1, C7], ![C3, 0, C6], ![C0, C2, C5], ![C4, C4, C4]]

/-- Sign pattern `s`: bit `i` set means coordinate `i` is negated. -/
def signOf (s : Fin 8) (i : Fin 3) : Bool := s.val.testBit i.val

/-- A McCooey vertex: generator `g` with signs `s`, cyclically shifted by `k`. -/
noncomputable def mcPoint (g : Fin 5) (s : Fin 8) (k : Fin 3) : ℝ³ :=
  WithLp.toLp 2 fun i => (if signOf s (i + k) then -1 else 1) * mcGen g (i + k)

/-- The deltoidal hexecontahedron (McCooey's coordinates): the cyclic
permutations of the five generators with all sign changes. -/
def deltoidalHexecontahedron : Set ℝ³ := {v | ∃ g s k, v = mcPoint g s k}

/-- A deltoidal hexecontahedron: the image of `deltoidalHexecontahedron` under a
similarity (an orthogonal map, possibly a reflection, a positive scaling and a
translation). -/
def IsDeltoidalHexecontahedron (V : Finset ℝ³) : Prop :=
  ∃ (c : ℝ³) (s : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ), 0 < s ∧
    M ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
    (V : Set ℝ³) = (fun x => c + s • M.toEuclideanLin x) '' deltoidalHexecontahedron

end DeltoidalHexecontahedron.DH

namespace DeltoidalHexecontahedron

/-- McCooey's 62 points (`DH.deltoidalHexecontahedron`) as a `Finset`. -/
noncomputable def mcCooey : Finset ℝ³ :=
  Finset.univ.image fun t : Fin 5 × Fin 8 × Fin 3 => DH.mcPoint t.1 t.2.1 t.2.2

theorem isDeltoidalHexecontahedron_mcCooey : DH.IsDeltoidalHexecontahedron mcCooey := by
  refine ⟨0, 1, 1, one_pos, one_mem _, ?_⟩
  ext v
  simp [mcCooey, DH.deltoidalHexecontahedron, eq_comm]

end DeltoidalHexecontahedron

end
