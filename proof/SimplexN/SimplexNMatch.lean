module

public import SimplexN.SimplexNRows
public import SimplexN.SimplexNLong
public import Simplex5.Simplex5Match

/-!
# The majority labels of three vertices

This follows `Simplex5Match`. The edges `AC` and `QH` of the inner simplex are nearly
horizontal, so their lifts are long, and each of them determines two majority
labels in one old triangle. The two pairs have no label in common, hence they
lie in different triangles. So the majority labels are never new ones.
-/

@[expose] public section

namespace SimplexN

open Simplex5 (Same Sorted height sign_sq miss_le not_same_of_disjoint exists_separated)

variable {N : ℕ}

/-- The majority labels `I, J, K` of the rows `x, y, z` of `A, C, Q`. -/
structure Matched (x y z : Label N → ℝ) (I J K : Fin 6) : Prop where
  ne : I ≠ J
  same : Same I J
  opp : ¬ Same I K
  xI : 1/2 < x (.inl I)
  yJ : 1/2 < y (.inl J)
  zK : 1/2 < z (.inl K)
  long : ‖mean x - mean y‖ ^ 2 ≤ 3 - 3/2 * ((1 - x (.inl I)) + (1 - y (.inl J)))
  short : ‖mean y - mean z‖ ^ 2 < 99/49

/-- Majority labels of rows at squared distance at least 3/4 are distinct. -/
theorem ne_of_far {x y : Label N → ℝ} (hx : Row x) (hy : Row y) {i j : Label N}
    (xi : 1/2 < x i) (yj : 1/2 < y j) (far : 3/4 ≤ ‖mean x - mean y‖ ^ 2) : i ≠ j := by
  rintro rfl
  -- The bound `3 e²` is strict, since `e < 1/2`.
  have pos : 0 < max (1/4) (max (1 - x i) (1 - y i)) := lt_max_of_lt_left (by norm_num)
  have lt : max (1/4) (max (1 - x i) (1 - y i)) < 1/2 :=
    max_lt (by norm_num) (max_lt (by linarith) (by linarith))
  have b := dist_mean_same hx hy pos ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  nlinarith

/-- The same for misses of at most 2/5, where 12/25 is enough. -/
theorem ne_of_near {x y : Label N → ℝ} (hx : Row x) (hy : Row y) {i j : Label N}
    (xi : 1 - x i ≤ 2/5) (yj : 1 - y j ≤ 2/5) (far : 12/25 < ‖mean x - mean y‖ ^ 2) : i ≠ j := by
  rintro rfl
  have b := dist_mean_same hx hy (by norm_num) xi yj
  norm_num at b far
  linarith

theorem exists_matched (K : Coupling N) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {A C T B Q P : Fin 6}
    (s : Sorted (fun i => σ * height K.u i) A C T B Q P) :
    ∃ I J k : Fin 6, Matched (K.w A) (K.w C) (K.w Q) I J k := by
  obtain ⟨H, d⟩ := exists_separated s
  have low (i j : Fin 6) : ‖Simplex5.vertex i - Simplex5.vertex j‖ ^ 2 -
      (σ * height K.u i - σ * height K.u j) ^ 2 ≤ ‖mean (K.w i) - mean (K.w j)‖ ^ 2 := by
    rw [sign_sq hσ]
    exact K.edge_le i j
  have nAC : A ≠ C := fun e => by
    have h := s.AC
    rw [e] at h
    exact lt_irrefl _ h
  have oAQ : ¬ Same A Q := fun h => s.opp (h.trans s.sBQ.symm)
  have oAH : ¬ Same A H := fun h => oAQ (h.trans d.sQH.symm)
  have oCQ : ¬ Same C Q := fun h => oAQ (s.sAC.trans h)
  have oCH : ¬ Same C H := fun h => oAH (s.sAC.trans h)
  have eAC := low A C
  have eQH := low Q H
  have eAQ := low A Q
  have eAH := low A H
  have eCQ := low C Q
  have eCH := low C H
  rw [Simplex5.dist_same nAC s.sAC] at eAC
  rw [Simplex5.dist_same d.ne d.sQH] at eQH
  rw [Simplex5.dist_opposite oAQ] at eAQ
  rw [Simplex5.dist_opposite oAH] at eAH
  rw [Simplex5.dist_opposite oCQ] at eCQ
  rw [Simplex5.dist_opposite oCH] at eCH
  have dAC := d.AC
  have dQH := d.QH
  have dAQ := d.AQ
  have dCQ := d.CQ
  have dCH := d.CH
  have rA := K.row A
  have rC := K.row C
  have rQ := K.row Q
  have rH := K.row H
  obtain ⟨I, J, IJ, sIJ, eIJ, long⟩ := long_edge rA rC (by linarith)
  obtain ⟨k, l, kl, skl, ekl, -⟩ := long_edge rQ rH (by linarith)
  have mI := rA.le_one (.inl I)
  have mJ := rC.le_one (.inl J)
  have mk := rQ.le_one (.inl k)
  have ml := rH.le_one (.inl l)
  have xI : 1/2 < K.w A (.inl I) := by linarith
  have yJ : 1/2 < K.w C (.inl J) := by linarith
  have zk : 1/2 < K.w Q (.inl k) := by linarith
  have wl : 1/2 < K.w H (.inl l) := by linarith
  have Ik := ne_of_far rA rQ xI zk (by linarith)
  have Jk := ne_of_far rC rQ yJ zk (by linarith)
  have Jl := ne_of_far rC rH yJ wl (by linarith)
  have Il : Sum.inl (β := Fin N) I ≠ .inl l := by
    rcases d.AH with h | ⟨h, g, g'⟩
    · exact ne_of_far rA rH xI wl (by linarith)
    · have m := miss_le eIJ eAC (dist_mean_le_misses rA rC (fun e => IJ (Sum.inl.inj e)) sIJ) g
      have m' := miss_le ekl eQH (dist_mean_le_misses rQ rH (fun e => kl (Sum.inl.inj e)) skl) g'
      exact ne_of_near rA rH (i := .inl I) (j := .inl l) (by linarith) (by linarith) (by linarith)
  have o := not_same_of_disjoint IJ kl sIJ skl (fun e => Ik (e ▸ rfl)) (fun e => Il (e ▸ rfl))
    (fun e => Jk (e ▸ rfl)) (fun e => Jl (e ▸ rfl))
  exact ⟨I, J, k, IJ, sIJ, o, xI, yJ, zk, long,
    dist_mean_opposite rC rQ (K.pos C) (i := .inl J) (k := .inl k)
      (fun h => o (sIJ.trans h)) yJ zk⟩

end SimplexN
