module

public import MinimalityExtra.FarFits
public import MinimalityExtra.NearGeometry
public import MinimalityExtra.RobustNopertsFrom
public import MinimalityExtra.WideRigid

/-!
# Robust Noperts from integer points and certificates

`points n P` are the first `n` points of a list `P` of integer triples. For such a solid every condition of
`robust_of_far_near` and `robustNopertsFrom_of_far_near` is a test with integers:

* rigidity at every view: six covers of the views (`rigid_points`) and nonnegative weights that put the origin into the hull
  (`zero_mem_points`);
* the near part: the rows and the cover of `MinimalityExtra.NearGeometry`;
* the far part: valid far tables of the points divided by a number `D` (`fitsOnlyWithin_points`);
* every point is a vertex of the hull: one separating integer vector for each point (`points_notMem_convexHull`).
-/

@[expose] public section

namespace MinimalityExtra.IntegerSolid
open Matrix Noperts Noperts.Pipeline
open NearCover (V3)
open scoped RealInnerProductSpace

/-- The point number `i` of a list of integer triples. -/
def entry (P : List V3) (i : ℕ) : V3 := P.getD i (0, 0, 0)

/-- An integer triple as a point of space. -/
noncomputable def vec (p : V3) : ℝ³ := !₂[(p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)]

/-- The first `n` points of the list. -/
noncomputable def points (n : ℕ) (P : List V3) : Fin n → ℝ³ := fun i => vec (entry P i)

/-- The integer inner product. -/
def idot (a b : V3) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

theorem inner_vec (a b : V3) : ⟪vec a, vec b⟫ = (idot a b : ℝ) := by
  simp only [vec, idot, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp
  ring

variable {n : ℕ} {P : List V3}

theorem scaled_points (hn : P.length = n) : NearCover.Scaled (points n P) 1 P :=
  ⟨one_pos, hn, fun i => by simp [points, vec, entry]⟩

/-- The list `Q` is the list `P`, padded with copies of the origin. -/
theorem scaled_wide_points {Q : List V3} (hn : P.length = n) (h14 : n ≤ 14) (hQ : Q = P ++ List.replicate (14 - n) (0, 0, 0)) :
    WideCover.Scaled (points n P) 1 Q := by
  have key (i : ℕ) : Q.getD i (0, 0, 0) = entry P i := by
    subst hQ
    rw [entry, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rcases lt_or_ge i P.length with h | h
    · rw [List.getElem?_append_left h]
    · rw [List.getElem?_append_right h, List.getElem?_eq_none h, List.getElem?_replicate]
      split <;> rfl
  refine ⟨⟨by rw [hQ, List.length_append, List.length_replicate, hn]; omega, h14, one_pos⟩, fun i => ?_, fun i hi => ?_⟩
  · rw [key]
    simp [points, vec]
  · rw [key, entry, List.getD_eq_getElem?_getD, List.getElem?_eq_none (hn.trans_le hi)]
    rfl

/-- **The origin lies in the hull**, by nonnegative integer weights that are not all zero. -/
theorem zero_mem_points (w : Fin n → ℕ) (hpos : 0 < ∑ i, w i)
    (h : ∑ i, (w i : ℤ) * (entry P i).1 = 0 ∧ ∑ i, (w i : ℤ) * (entry P i).2.1 = 0 ∧ ∑ i, (w i : ℤ) * (entry P i).2.2 = 0) :
    (0 : ℝ³) ∈ convexHull ℝ (Set.range (points n P)) := by
  have hS : (0 : ℝ) < ∑ i, (w i : ℝ) := by exact_mod_cast hpos
  have m := (convex_convexHull ℝ (Set.range (points n P))).centerMass_mem (t := Finset.univ) (w := fun i => (w i : ℝ))
    (z := points n P) (fun i _ => Nat.cast_nonneg _) hS (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hz : ∑ i, (w i : ℝ) • points n P i = 0 := by
    obtain ⟨h0, h1, h2⟩ := h
    ext c
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    fin_cases c
    · simpa [points, vec] using congrArg (Int.cast (R := ℝ)) h0
    · simpa [points, vec] using congrArg (Int.cast (R := ℝ)) h1
    · simpa [points, vec] using congrArg (Int.cast (R := ℝ)) h2
  rwa [Finset.centerMass, hz, smul_zero] at m

/-- **Every point is a vertex of the hull**, if for each point the integer vector `d` separates it from the others. -/
theorem points_notMem_convexHull (d : Fin n → V3)
    (h : ∀ i j : Fin n, j ≠ i → idot (d i) (entry P j) < idot (d i) (entry P i)) (i : Fin n) :
    points n P i ∉ convexHull ℝ (points n P '' {j | j ≠ i}) :=
  notMem_convexHull_of_separated (d := fun i => vec (d i))
    (fun i j hj => by rw [points, points, inner_vec, inner_vec]; exact_mod_cast h i j hj) i

/-- **The near part**: if a shadow fits into a shadow and the relative rotation is small, the orientations are equal. -/
theorem near_points {D : NearCover.Dat} (hn : P.length = n) (rows : NearCover.rowsOk D.tab P = true) (good : NearCover.Good D [(0, 0, 1)])
    (hR : 0 < D.R) : ∀ Ri ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ o,
      (3 * (D.R : ℝ) ^ 2 - 1) / ((D.R : ℝ) ^ 2 + 1) ≤ (Roᵀ * Ri).trace → ShadowFits (points n P) Ri o Ro → Ri = Ro :=
  fun _ hRi _ hRo _ ht hf => NearCover.eq_of_shadowFits (scaled_points hn) rows good hR hRi hRo ht hf

/-- **The far part**: valid far tables of the rational points `q`, which are the integer points divided by `D`. -/
theorem fitsOnlyWithin_points [NeZero n] {q : Fin n → Fin 3 → ℚ} {D : ℚ} {R : ℕ}
    (hq : ∀ i, q i 0 = (entry P i).1 / D ∧ q i 1 = (entry P i).2.1 / D ∧ q i 2 = (entry P i).2.2 / D)
    (hv : ∀ i, (1 / 100 : ℚ) ≤ q i 0 ^ 2 + q i 1 ^ 2 + q i 2 ^ 2 ∧ q i 0 ^ 2 + q i 1 ^ 2 + q i 2 ^ 2 ≤ (1 - 1 / 10 ^ 12) ^ 2)
    (h : @FarTree.FarTablesValid (SolidModel.ofVertices n q hv) 0 (1 / R ^ 2)) : FitsOnlyWithin (points n P) R := by
  refine FitsOnlyWithin.of_smul (c := 1 / (D : ℝ)) ?_
  have e : (fun i => (1 / (D : ℝ)) • points n P i) = fun i => toR3 (q i) := by
    funext i
    obtain ⟨h0, h1, h2⟩ := hq i
    ext c
    fin_cases c
    · simp [points, vec, toR3, h0]; ring
    · simp [points, vec, toR3, h1]; ring
    · simp [points, vec, toR3, h2]; ring
  rw [e]
  exact MinimalityExtra.fitsOnlyWithin_of_farTables hv h

end MinimalityExtra.IntegerSolid
