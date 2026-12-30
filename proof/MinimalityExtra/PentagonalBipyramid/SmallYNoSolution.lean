module

public import MinimalityExtra.PentagonalBipyramid.SmallYCover
public import MinimalityExtra.PentagonalBipyramid.SmallYCoverSound
public import MinimalityExtra.PentagonalBipyramid.SmallYWallCover
public import MinimalityExtra.PentagonalBipyramid.SmallYWallCoverSound

/-!
# The case `y ≤ 1`: `Reduced` has no solution

`smallN` has `n ≤ 1/10`, `corner` has the corner `n = 1`, `y = 1`, `D = 0`, and the boxes of `SmallYCover.lean` have the rest.
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.SmallY

open Cover in
/-- One box of the cover. The ends are in units of `2⁻²⁴`; the ranges of `g` and `B` are those of `Reduced`. -/
theorem box_empty {n y D g B tau : ℝ} (h : Reduced n y D g B tau) {m c : ℕ} {n0 n1 y1 D0 D1 : ℕ}
    (e : run m c [⟨n0, n1, 0, y1, D0, D1, 0, 85983232, 0, 33554432⟩] = true)
    (h0 : (n0 : ℝ) ≤ 16777216 * n) (h1 : 16777216 * n ≤ n1) (h2 : 16777216 * y ≤ y1) (h3 : (D0 : ℝ) ≤ 16777216 * D)
    (h4 : 16777216 * D ≤ D1) : False := by
  refine run_sound h _ _ _ e _ (List.mem_singleton.2 rfl) ⟨h0, ⟨h.n0.le, h1⟩, L_zero h.y0.le, ⟨h.y0.le, h2⟩, h3, ⟨h.D0.le, h4⟩,
    L_zero h.g_pos.le, ⟨h.g_pos.le, ?_⟩, L_zero h.B0.le, ⟨h.B0.le, ?_⟩⟩
  · have := h.g_lt; push_cast; linarith
  · have := h.B_lt_two; push_cast; linarith

/-- **`Reduced` has no solution.** -/
theorem reduced_empty {n y D g B tau : ℝ} (h : Reduced n y D g B tau) : False := by
  have y1 := h.y1
  have D0 := h.D0
  have D1 := h.D_lt_one
  have n1 := h.n_lt
  rcases le_total n (1 / 10) with a | a
  · exact smallN h a
  rcases le_total n (256 / 1024) with b | b
  · exact box_empty h Cover.cover1 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total n (512 / 1024) with c | c
  · exact box_empty h Cover.cover2 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total n (973 / 1024) with d | d
  · exact box_empty h Cover.cover3 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (1075 / 1024) n with e | e
  · exact box_empty h Cover.cover4 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total (51 / 1024) D with f | f
  · exact box_empty h Cover.cover5 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)
  rcases le_total y (973 / 1024) with g | g
  · exact box_empty h Cover.cover6 (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)
  exact corner h (by linarith) (by linarith) (by linarith) (by linarith)

end MinimalityExtra.PentagonalBipyramid.SmallY

/-!
## The case `y ≤ 1` has no solution

The boxes of `SmallYWallCover.lean` exclude both kinds of points of the wall case, so a solution with `y ≤ 1` gives `Reduced`, and
that has no solution. The case `n ≤ 1/10` is `no_solution_small`.
-/

namespace MinimalityExtra.PentagonalBipyramid.SmallY

open WallEnd FiveRows Cover

/-- A point of the wall case lies in the box of the cover. -/
theorem WallEnd.Base.in_root {n D g x B t : ℝ} (h : Base n D g x B t) (n1 : 1 / 10 ≤ n) (n6 : n ≤ 6) (D1 : 1 / 50 ≤ D)
    (D5 : D ≤ 16 / 5) : In Wall.root n 1 D g B := by
  have g1 := h.g1
  have B1 := h.B1
  refine ⟨?_, ⟨h.n0.le, ?_⟩, L_zero zero_le_one, U_one, ?_, ⟨h.D0.le, ?_⟩, L_zero h.g0.le, ⟨h.g0.le, ?_⟩, L_zero h.B0.le, ⟨h.B0.le, ?_⟩⟩ <;>
    (try unfold Cover.L) <;> simp only [Wall.root] <;> push_cast <;> linarith

/-- **There is no point of the first kind.** -/
theorem no_branchI {n D g x B t : ℝ} (h : BranchI n D g x B t) (n1 : 1 / 10 ≤ n) (n6 : n ≤ 6) (D1 : 1 / 50 ≤ D)
    (D5 : D ≤ 16 / 5) : False :=
  Wall.run_sound (fun _ _ z d e b => Wall.leafI_ok h b z d e) _ _ _ Wall.coverI _ (List.mem_singleton.2 rfl)
    (h.toBase.in_root n1 n6 D1 D5)

/-- **There is no point of the second kind.** -/
theorem no_branchII {n D g x B t : ℝ} (h : BranchII n D g x B t) (n1 : 1 / 10 ≤ n) (n6 : n ≤ 6) (D1 : 1 / 50 ≤ D)
    (D5 : D ≤ 16 / 5) : False :=
  Wall.run_sound (fun _ _ z _ e b => Wall.leafII_ok h b z e) _ _ _ Wall.coverII _ (List.mem_singleton.2 rfl)
    (h.toBase.in_root n1 n6 D1 D5)

/-- **The wall case is empty** for `n > 1/10`. -/
theorem no_wallPoint {n y D g B tau t : ℝ} (R : Rows n y D g B tau) (n1 : 1 / 10 < n) (n6 : n ≤ 6) (D5 : D ≤ 16 / 5) :
    ¬ WallPoint n y D g B tau t := by
  intro h
  obtain ⟨s, hs⟩ := canonical (four_of_wallPoint R h)
  have D1 := (smallD hs n1).le
  exact hs.elim (fun k => no_branchI k n1.le n6 D1 D5) (fun k => no_branchII k n1.le n6 D1 D5)

/-- **The case `y ≤ 1` has no solution.** -/
theorem no_solution_le_one (S : Shape) (M0 : Solution S) (y1 : S.y ≤ 1) : False := by
  rcases le_or_gt S.n (1 / 10) with a | a
  · exact no_solution_small S M0 y1 a
  · obtain ⟨tau, R, D5, -, n6, h | h⟩ := reduced_of_solution_v S M0 y1
    · exact reduced_empty h
    · exact no_wallPoint R a n6.le D5.le h

end MinimalityExtra.PentagonalBipyramid.SmallY
