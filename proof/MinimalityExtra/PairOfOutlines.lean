module

public import MinimalityExtra.PentagonOutline
public import MinimalityExtra.FacePlane

/-!
# Two outlines of a solid, without lengths and angles

* `convex_of_turns`: A closed path that turns left at each corner is a convex polygon, if it is reached from a convex polygon by a linear change of the view with left turns only.
* `unimodal_outline`: On a convex polygon, a linear function is unimodal.
* `consecutiveCornersOfAnOutline`: The condition for one outline.
* `twoOutlinesWithOppositeTurnsAreLocallyRupert`: Two outlines, for all linear images of the solid.
* `bipyramidOverAFoldedPentagonIsLocallyRupert`: A family with five parameters. `member_faces` and `member_not_flat` are about one of its solids.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra

namespace MinimalityExtra.PairOfOutlines

open _root_.MinimalityExtra.LeverPentagon (S Ccw index_ne)
open _root_.MinimalityExtra.PentagonOutline (Turns turns_of_outline turns_eventually peak S_smul strict)

/-! ### Areas on the screen -/

/-- Twice the signed area of the triangle `a b c` on the screen of `z`. -/
noncomputable def D (z a b c : ℝ³) : ℝ := det3 (b - a) (c - a) z

theorem D_turn (z a b c : ℝ³) : det3 (b - a) (c - b) z = D z a b c := by simp only [D, det3, PiLp.sub_apply]; ring

theorem D_cyc (z a b c : ℝ³) : D z a b c = D z b c a := by simp only [D, det3, PiLp.sub_apply]; ring

theorem D_area (z a b c d : ℝ³) : D z b c d = D z a b c + D z a c d - D z a b d := by simp only [D, det3, PiLp.sub_apply]; ring

theorem D_four (z a b c d e : ℝ³) : D z a b c * D z a d e - D z a b d * D z a c e + D z a b e * D z a c d = 0 := by
  simp only [D, det3, PiLp.sub_apply]; ring

theorem D_comb (z u a b c : ℝ³) (s t : ℝ) : D (s • z + t • u) a b c = s * D z a b c + t * D u a b c := by
  simp only [D, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem D_smul (z a b c : ℝ³) (s : ℝ) : D (s • z) a b c = s * D z a b c := by
  simp only [D, det3, PiLp.smul_apply, smul_eq_mul]; ring

/-! ### A closed path that turns left and is a limit of convex polygons is convex

The corners are `q 0, q 1, …` with the period `m`. -/

section Path
variable {q : ℕ → ℝ³} {m : ℕ} {z : ℝ³}

/-- The closed path turns left at each corner, and no triangle is clockwise. Then all corners are strictly to the left of each side. -/
theorem sides_of_turns (per : ∀ i, q (i + m) = q i) (hn : ∀ i a b, 0 < a → a < b → b < m → 0 ≤ D z (q i) (q (i + a)) (q (i + b)))
    (ht : ∀ i, 0 < D z (q i) (q (i + 1)) (q (i + 2))) (i b : ℕ) (h2 : 2 ≤ b) (hb : b < m) : 0 < D z (q i) (q (i + 1)) (q (i + b)) := by
  induction b, h2 using Nat.le_induction with
  | base => exact ht i
  | succ b h2 ih =>
    have h1b := ih (by omega)
    refine lt_of_le_of_ne (hn i 1 (b + 1) one_pos (by omega) hb) fun h0 => ?_
    -- the last corner is strictly to the left
    have last : 0 < D z (q i) (q (i + 1)) (q (i + (m - 1))) := by
      have := ht (i + (m - 1))
      rw [show i + (m - 1) + 1 = i + m by omega, show i + (m - 1) + 2 = i + 1 + m by omega, per, per, D_cyc] at this
      exact this
    rcases Nat.lt_or_ge (b + 1) (m - 1) with hlt | hge
    · have p1 := D_four z (q i) (q (i + 1)) (q (i + b)) (q (i + (b + 1))) (q (i + (m - 1)))
      have p2 := D_four z (q i) (q (i + 1)) (q (i + b)) (q (i + (b + 1))) (q (i + (b + 2)))
      rw [← h0] at p1 p2
      have n1 := hn i b (b + 1) (by omega) (by omega) hb
      have n2 := hn i (b + 1) (m - 1) (by omega) hlt (by omega)
      have n3 := hn i b (b + 2) (by omega) (by omega) (by omega)
      have e1 : D z (q i) (q (i + b)) (q (i + (b + 1))) = 0 := by
        have := mul_nonneg h1b.le n2
        have := mul_nonneg last.le n1
        exact (mul_eq_zero.1 (by linarith : D z (q i) (q (i + 1)) (q (i + (m - 1))) * D z (q i) (q (i + b)) (q (i + (b + 1))) = 0)).resolve_left last.ne'
      have e2 : D z (q i) (q (i + (b + 1))) (q (i + (b + 2))) = 0 := by
        rw [e1] at p2
        exact (mul_eq_zero.1 (by linarith only [p2] : D z (q i) (q (i + 1)) (q (i + b)) * D z (q i) (q (i + (b + 1)))
          (q (i + (b + 2))) = 0)).resolve_left h1b.ne'
      have t := ht (i + b)
      rw [show i + b + 1 = i + (b + 1) by omega, show i + b + 2 = i + (b + 2) by omega, D_area z (q i), e1, e2] at t
      linarith only [n3, t]
    · rw [show m - 1 = b + 1 by omega] at last
      exact last.ne h0

/-- If all corners are strictly to the left of each side, then all triangles are counterclockwise. -/
theorem triangles_of_sides (per : ∀ i, q (i + m) = q i) (hs : ∀ i b, 2 ≤ b → b < m → 0 < D z (q i) (q (i + 1)) (q (i + b)))
    (i a b : ℕ) (ha : 0 < a) (hab : a < b) (hb : b < m) : 0 < D z (q i) (q (i + a)) (q (i + b)) := by
  have next : ∀ a, 0 < a → a + 1 < m → 0 < D z (q i) (q (i + a)) (q (i + (a + 1))) := by
    intro a h0 h1
    have := hs (i + a) (m - a) (by omega) (by omega)
    rwa [show i + a + (m - a) = i + m by omega, per, ← D_cyc, show i + a + 1 = i + (a + 1) by omega] at this
  rcases Nat.lt_or_ge a 2 with h | h
  · obtain rfl : a = 1 := by omega
    exact hs i b (by omega) hb
  induction b, hab using Nat.le_induction with
  | base => exact next a ha hb
  | succ b hab ih =>
    have hab : a < b := hab
    have p := D_four z (q i) (q (i + 1)) (q (i + a)) (q (i + b)) (q (i + (b + 1)))
    have h1 := mul_pos (hs i a h (by omega)) (next b (by omega) hb)
    have h2 := mul_pos (hs i (b + 1) (by omega) hb) (ih (by omega))
    exact pos_of_mul_pos_right (by linarith : 0 < D z (q i) (q (i + 1)) (q (i + b)) * D z (q i) (q (i + a)) (q (i + (b + 1)))) (hs i b (by omega) (by omega)).le

end Path

/-- Finitely many numbers move linearly from `f j > 0` to `g j`. If they cannot all be nonnegative with one of them zero, then all `g j` are positive. -/
theorem no_first_zero {ι : Type*} [Finite ι] {f g : ι → ℝ} (hf : ∀ j, 0 < f j)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → (∀ j, 0 ≤ (1 - t) * f j + t * g j) → ∀ j, 0 < (1 - t) * f j + t * g j) (j : ι) : 0 < g j := by
  by_contra hj
  have : Nonempty {j // g j ≤ 0} := ⟨⟨j, not_lt.1 hj⟩⟩
  obtain ⟨⟨a, ha⟩, hm⟩ := Finite.exists_min fun j : {j // g j ≤ 0} => f j / (f j - g j)
  have da : 0 < f a - g a := by linarith [hf a]
  have t0 : 0 < f a / (f a - g a) := div_pos (hf a) da
  have t1 : f a / (f a - g a) ≤ 1 := (div_le_one da).2 (by linarith)
  have ez : f a / (f a - g a) * (f a - g a) = f a := div_mul_cancel₀ _ da.ne'
  set t := f a / (f a - g a) with ht
  have := h t t0 t1 (fun l => ?_) a
  · linarith
  · rcases lt_or_ge 0 (g l) with hl | hl
    · have := mul_nonneg (sub_nonneg.2 t1) (hf l).le
      have := mul_pos t0 hl
      linarith
    · have := (le_div_iff₀ (by linarith [hf l] : 0 < f l - g l)).1 (hm ⟨l, hl⟩)
      linarith

/-- The closed path `P` is a convex polygon in the view `u`, and it turns left at each corner in the view `y`. Then it is a convex polygon in the view `y`. -/
theorem convex_of_turns {k : ℕ} {P : Fin (k + 3) → ℝ³} {u y : ℝ³} (hu : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < D u (P i) (P (i + 1)) (P j))
    (hy : ∀ i, 0 < D y (P i) (P (i + 1)) (P (i + 2))) (i j : Fin (k + 3)) (h1 : j ≠ i) (h2 : j ≠ i + 1) : 0 < D y (P i) (P (i + 1)) (P j) := by
  set c : ℕ → Fin (k + 3) := fun a => ⟨a % (k + 3), Nat.mod_lt _ (by omega)⟩ with hc
  have ca : ∀ a b, c (a + b) = c a + c b := fun a b => Fin.ext (Nat.add_mod a b _)
  have c1 : c 1 = 1 := rfl
  have c2 : c 2 = 2 := rfl
  have ci : ∀ i : Fin (k + 3), c i.val = i := fun i => Fin.ext (Nat.mod_eq_of_lt i.2)
  have cv : ∀ a, a < k + 3 → (c a).val = a := fun a h => Nat.mod_eq_of_lt h
  have c0 : c (k + 3) = 0 := Fin.ext (Nat.mod_self _)
  clear_value c
  set q : ℕ → ℝ³ := fun a => P (c a) with hq
  have q1 : ∀ i : ℕ, q (i + 1) = P (c i + 1) := fun i => by simp only [hq, ca, c1]
  have q2 : ∀ i : ℕ, q (i + 2) = P (c i + 2) := fun i => by simp only [hq, ca, c2]
  have per : ∀ i, q (i + (k + 3)) = q i := fun i => by
    show P (c (i + (k + 3))) = P (c i)
    rw [ca, c0, add_zero]
  have su : ∀ i b, 2 ≤ b → b < k + 3 → 0 < D u (q i) (q (i + 1)) (q (i + b)) := by
    intro i b hb hb'
    rw [q1]
    refine hu _ _ (fun e => ?_) fun e => ?_
    · rw [ca, add_eq_left] at e
      have := congrArg Fin.val e
      rw [cv b hb', Fin.val_zero] at this; omega
    · rw [ca, add_right_inj, ← c1] at e
      have := congrArg Fin.val e
      rw [cv b hb', cv 1 (by omega)] at this; omega
  have tu := triangles_of_sides per su
  let ι := {p : Fin (k + 3) × Fin (k + 3) × Fin (k + 3) // 0 < p.2.1.val ∧ p.2.1.val < p.2.2.val}
  let F : ℝ³ → ι → ℝ := fun z p => D z (P p.1.1) (P (p.1.1 + p.1.2.1)) (P (p.1.1 + p.1.2.2))
  have hF : ∀ z (p : ι), F z p = D z (q p.1.1.val) (q (p.1.1.val + p.1.2.1.val)) (q (p.1.1.val + p.1.2.2.val)) := fun z p => by
    simp only [F, hq, ca, ci]
  have hF' : ∀ z (i a b : ℕ) (_ : 0 < a) (_ : a < b) (_ : b < k + 3), ∃ p : ι, D z (q i) (q (i + a)) (q (i + b)) = F z p := fun z i a b h0 h1 h2 => by
    refine ⟨⟨(c i, c a, c b), ?_⟩, ?_⟩
    · simp only [cv a (by omega), cv b h2]; exact ⟨h0, h1⟩
    · simp only [F, hq, ca]
  have ty : ∀ p : ι, 0 < F y p := by
    refine no_first_zero (f := F u) (fun p => by rw [hF]; exact tu _ _ _ p.2.1 p.2.2 p.1.2.2.2) fun t t0 t1 hn p => ?_
    have e : ∀ a b d, (1 - t) * D u a b d + t * D y a b d = D ((1 - t) • u + t • y) a b d := fun a b d => (D_comb _ _ _ _ _ _ _).symm
    rw [hF, hF, e]
    refine triangles_of_sides per (sides_of_turns per (fun i a b h0 h1 h2 => ?_) fun i => ?_) _ _ _ p.2.1 p.2.2 p.1.2.2.2
    · obtain ⟨p', hp'⟩ := hF' ((1 - t) • u + t • y) i a b h0 h1 h2
      rw [hp']
      have := hn p'
      simp only [F, e] at this
      exact this
    · rw [← e]
      have h1 := mul_nonneg (sub_nonneg.2 t1) (su i 2 le_rfl (by omega)).le
      have h2 := mul_pos t0 (hy (c i))
      rw [q1, q2] at h1 ⊢
      exact add_pos_of_nonneg_of_pos h1 h2
  have b0 : (j - i).val ≠ 0 := fun e => h1 (sub_eq_zero.1 (Fin.ext e))
  have b1 : (j - i).val ≠ 1 := fun e => h2 (by
    have : j - i = 1 := Fin.ext (by rw [e, ← c1, cv 1 (by omega)])
    rw [← this, add_sub_cancel])
  have := ty ⟨(i, 1, j - i), by
    show 0 < (1 : Fin (k + 3)).val ∧ (1 : Fin (k + 3)).val < (j - i).val
    rw [← c1, cv 1 (by omega)]; omega⟩
  simpa only [F, add_sub_cancel] using this

/-! ### A linear function on a convex polygon is unimodal -/

/-- The height along `u` is constant along `y`. At a corner `b` with the neighbors `a` and `c` of a convex polygon on the screen of `y`, `u` cannot be perpendicular to both sides. -/
theorem not_level {u y a b c : ℝ³} (hu : u ≠ 0) (hy : ⟪u, y⟫ = 0) (h : D y a b c ≠ 0) (h1 : ⟪u, a - b⟫ = 0) (h2 : ⟪u, c - b⟫ = 0) : False := by
  apply hu
  have key : ∀ i, D y a b c * u i = 0 := by
    simp only [FacePlane.in3, PiLp.sub_apply] at hy h1 h2
    intro i
    simp only [D, det3, PiLp.sub_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination (-((a 1 - b 1) * (c 2 - b 2) - (a 2 - b 2) * (c 1 - b 1))) * hy + (-((c 1 - b 1) * y 2 - (c 2 - b 2) * y 1)) * h1 + (-(y 1 * (a 2 - b 2) - y 2 * (a 1 - b 1))) * h2
    · linear_combination (-((a 2 - b 2) * (c 0 - b 0) - (a 0 - b 0) * (c 2 - b 2))) * hy + (-((c 2 - b 2) * y 0 - (c 0 - b 0) * y 2)) * h1 + (-(y 2 * (a 0 - b 0) - y 0 * (a 2 - b 2))) * h2
    · linear_combination (-((a 0 - b 0) * (c 1 - b 1) - (a 1 - b 1) * (c 0 - b 0))) * hy + (-((c 0 - b 0) * y 1 - (c 1 - b 1) * y 0)) * h1 + (-(y 0 * (a 1 - b 1) - y 1 * (a 0 - b 0))) * h2
  ext i
  exact (mul_eq_zero.1 (key i)).resolve_left h

/-- The heights of four points, if the height is constant along `y`. -/
theorem heights {u y : ℝ³} (hy : ⟪u, y⟫ = 0) (a b c d : ℝ³) :
    D y a b c * ⟪u, d - b⟫ = D y a b d * ⟪u, c - b⟫ + D y b c d * ⟪u, a - b⟫ := by
  simp only [FacePlane.in3, PiLp.sub_apply] at hy ⊢
  simp only [D, det3, PiLp.sub_apply]
  linear_combination (-1 : ℝ) * (((a 1 - b 1) * (c 2 - b 2) - (a 2 - b 2) * (c 1 - b 1)) * (d 0 - b 0) + ((a 2 - b 2) * (c 0 - b 0) - (a 0 - b 0) * (c 2 - b 2)) * (d 1 - b 1) + ((a 0 - b 0) * (c 1 - b 1) - (a 1 - b 1) * (c 0 - b 0)) * (d 2 - b 2)) * hy

/-- The closed path `P` is a convex polygon in the view `y`, and the height along `u` is constant along `y`. Then not every pair of neighbors misses a peak. -/
theorem unimodal_outline {k : ℕ} {P : Fin (k + 3) → ℝ³} {u y : ℝ³} (hu : u ≠ 0) (hy : ⟪u, y⟫ = 0)
    (hP : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < D y (P i) (P (i + 1)) (P j))
    (H : ∀ p, ∃ i, i ≠ p ∧ i ≠ p + 1 ∧ ⟪u, P (i - 1)⟫ ≤ ⟪u, P i⟫ ∧ ⟪u, P (i + 1)⟫ ≤ ⟪u, P i⟫) : False := by
  have ne := fun i : Fin (k + 3) => index_ne (k := k + 2) (by omega) i
  have turn : ∀ i, 0 < D y (P (i - 1)) (P i) (P (i + 1)) := fun i => by
    have := hP (i - 1) (i + 1) (fun e => (ne (i - 1)).2 (by rw [sub_add_cancel]; exact e.symm)) (fun e => (ne i).1 (by rw [sub_add_cancel] at e; exact e.symm))
    rwa [sub_add_cancel] at this
  have ht : ∀ i j, j ≠ i → j ≠ i + 1 → j ≠ i - 1 → D y (P (i - 1)) (P i) (P (i + 1)) * ⟪u, P j - P i⟫ =
      D y (P (i - 1)) (P i) (P j) * ⟪u, P (i + 1) - P i⟫ + D y (P i) (P (i + 1)) (P j) * ⟪u, P (i - 1) - P i⟫ ∧ 0 < D y (P (i - 1)) (P i) (P j) := fun i j h0 h1 h2 => by
    have := hP (i - 1) j h2 (by rwa [sub_add_cancel])
    rw [sub_add_cancel] at this
    exact ⟨heights hy _ _ _ _, this⟩
  have s : ∀ a b, ⟪u, P a - P b⟫ = ⟪u, P a⟫ - ⟪u, P b⟫ := fun a b => inner_sub_right _ _ _
  -- a peak is a highest corner
  have top : ∀ i, ⟪u, P (i - 1)⟫ ≤ ⟪u, P i⟫ → ⟪u, P (i + 1)⟫ ≤ ⟪u, P i⟫ → ∀ j, ⟪u, P j⟫ ≤ ⟪u, P i⟫ := by
    intro i h1 h2 j
    by_cases e0 : j = i
    · rw [e0]
    by_cases e1 : j = i + 1
    · rwa [e1]
    by_cases e2 : j = i - 1
    · rwa [e2]
    obtain ⟨e, p⟩ := ht i j e0 e1 e2
    have a1 := mul_nonneg p.le (by rw [s]; linarith : 0 ≤ -⟪u, P (i + 1) - P i⟫)
    have a2 := mul_nonneg (hP i j e0 e1).le (by rw [s]; linarith : 0 ≤ -⟪u, P (i - 1) - P i⟫)
    have := nonpos_of_mul_nonpos_right (by linarith : D y (P (i - 1)) (P i) (P (i + 1)) * ⟪u, P j - P i⟫ ≤ 0) (turn i)
    rw [s] at this; linarith
  -- a second highest corner is a neighbor
  have far : ∀ i j, ⟪u, P (i - 1)⟫ ≤ ⟪u, P i⟫ → ⟪u, P (i + 1)⟫ ≤ ⟪u, P i⟫ → ⟪u, P j⟫ = ⟪u, P i⟫ → j ≠ i → j ≠ i + 1 → j ≠ i - 1 → False := by
    intro i j h1 h2 h3 e0 e1 e2
    obtain ⟨e, p⟩ := ht i j e0 e1 e2
    have p' := hP i j e0 e1
    have a1 := mul_nonneg p.le (by rw [s]; linarith : 0 ≤ -⟪u, P (i + 1) - P i⟫)
    have a2 := mul_nonneg p'.le (by rw [s]; linarith : 0 ≤ -⟪u, P (i - 1) - P i⟫)
    rw [s j, h3, sub_self, mul_zero] at e
    refine not_level hu hy (turn i).ne' ?_ ?_
    · exact (mul_eq_zero.1 (by linarith : D y (P i) (P (i + 1)) (P j) * ⟪u, P (i - 1) - P i⟫ = 0)).resolve_left p'.ne'
    · exact (mul_eq_zero.1 (by linarith : D y (P (i - 1)) (P i) (P j) * ⟪u, P (i + 1) - P i⟫ = 0)).resolve_left p.ne'
  obtain ⟨i, -, -, i1, i2⟩ := H 0
  obtain ⟨j, j0, j1, j2, j3⟩ := H i
  obtain ⟨l, l0, l1, l2, l3⟩ := H (i - 1)
  rw [sub_add_cancel] at l1
  have ej := le_antisymm (top i i1 i2 j) (top j j2 j3 i)
  have el := le_antisymm (top i i1 i2 l) (top l l2 l3 i)
  by_cases hj : j = i - 1
  · by_cases hl : l = i + 1
    · subst hj hl
      exact not_level hu hy (turn i).ne' (by rw [s, ej, sub_self]) (by rw [s, el, sub_self])
    · exact far i l i1 i2 el l1 hl l0
  · exact far i j i1 i2 ej j0 j1 hj

/-! ### One outline -/

section Outline
variable {n k : ℕ} {x : Fin n → ℝ³} {r : Fin (k + 3) → Fin n}

/-- The turn of the path at the corner `r (i + 1)`, in the view `z`. -/
noncomputable def turn (x : Fin n → ℝ³) (r : Fin (k + 3) → Fin n) (i : Fin (k + 3)) (z : ℝ³) : ℝ :=
  det3 (x (r (i + 1)) - x (r i)) (x (r (i + 2)) - x (r (i + 1))) z

theorem turn_smul (i : Fin (k + 3)) (s : ℝ) (z : ℝ³) : turn x r i (s • z) = s * turn x r i z := by
  simp only [turn, D_turn, D_smul]

theorem sides (hr : Function.Injective r) {s : ℝ} {u : ℝ³} (h : Turns x s u r) (i j : Fin (k + 3)) (h1 : j ≠ i) (h2 : j ≠ i + 1) :
    0 < D (s • u) (x (r i)) (x (r (i + 1))) (x (r j)) := h.2 i (r j) (hr.ne h1) (hr.ne h2)

theorem turn_pos (hr : Function.Injective r) {s : ℝ} {u : ℝ³} (h : Turns x s u r) (i : Fin (k + 3)) : 0 < s * turn x r i u := by
  have ne := fun i : Fin (k + 3) => index_ne (k := k + 2) (by omega) i
  have e : i + 2 = i + 1 + 1 := by
    rw [add_assoc]; exact congrArg (i + ·) (Fin.ext (Nat.add_mod 1 1 (k + 3)))
  rw [← turn_smul, turn, D_turn]
  exact sides hr h i (i + 2) (by rw [e]; exact (ne i).2.symm) (by rw [e]; exact (ne (i + 1)).1.symm)

/-- The main step. -/
theorem nonneg (hr : Function.Injective r) (hL : ¬ IsLocallyRupert (univ.image x)) {s : ℝ} {u z : ℝ³} (h : Turns x s u r)
    (hz : ∀ i, 0 ≤ s * turn x r i z) : 0 ≤ ⟪u, z⟫ := by
  by_contra hneg
  push Not at hneg
  have hu : u ≠ 0 := by rintro rfl; simp at hneg
  have huu : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  have ss : s * s = 1 := by rcases h.1 with rfl | rfl <;> norm_num
  -- the view between `u` and `z` that is perpendicular to `u`
  have hy : ⟪u, (-⟪u, z⟫ * s) • u + (⟪u, u⟫ * s) • z⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  refine unimodal_outline (P := fun i => x (r i)) hu hy (convex_of_turns (u := s • u) (sides hr h) fun i => ?_) (peak (k := k + 2) (by omega) hr h hL)
  have h1 := turn_pos hr h i
  have h2 := hz i
  rw [turn, D_turn] at h1 h2
  rw [D_comb]
  have := mul_pos (neg_pos.2 hneg) h1
  have := mul_nonneg huu.le h2
  linarith

theorem sign_of_mul (hr : Function.Injective r) {s : ℝ} {u z : ℝ³} (h : Turns x s u r) {i : Fin (k + 3)} (hz : 0 ≤ turn x r i u * turn x r i z) :
    0 ≤ s * turn x r i z := by
  have ss : s * s = 1 := by rcases h.1 with rfl | rfl <;> norm_num
  refine nonneg_of_mul_nonneg_right ?_ (turn_pos hr h i)
  calc 0 ≤ turn x r i u * turn x r i z := hz
    _ = s * turn x r i u * (s * turn x r i z) := by linear_combination (-(turn x r i u * turn x r i z)) * ss

theorem _root_.MinimalityExtra.consecutiveCornersOfAnOutline : ConsecutiveCornersOfAnOutline := by
  intro n k x r hr hL b z
  refine ⟨fun u ho hz h0 => ?_, fun u hu => ?_⟩
  · obtain ⟨s, hs⟩ := turns_of_outline (k := k + 2) (by omega) hr ho
    exact strict h0 ((turns_eventually hs).mono fun w hw => nonneg hr hL hw fun i => sign_of_mul hr hs (hz i))
  · refine closure_minimal (t := {u | 0 ≤ ⟪u, z⟫}) (fun w hw => ?_) (isClosed_le continuous_const (by fun_prop)) hu
    obtain ⟨s, hs⟩ := turns_of_outline (k := k + 2) (by omega) hr hw.1
    exact nonneg hr hL hs fun i => sign_of_mul hr hs (hw.2 i)

end Outline

/-! ### Linear maps -/

theorem det3_map (A : ℝ³ →ₗ[ℝ] ℝ³) (a b c : ℝ³) :
    det3 (A a) (A b) (A c) = det3 (A !₂[1, 0, 0]) (A !₂[0, 1, 0]) (A !₂[0, 0, 1]) * det3 a b c := by
  have e : ∀ v : ℝ³, v = v 0 • !₂[1, 0, 0] + v 1 • !₂[0, 1, 0] + v 2 • !₂[0, 0, 1] := fun v => by ext i; fin_cases i <;> simp
  have e' : ∀ v : ℝ³, A v = v 0 • A !₂[1, 0, 0] + v 1 • A !₂[0, 1, 0] + v 2 • A !₂[0, 0, 1] := fun v => by
    conv_lhs => rw [e v]
    simp only [map_add, map_smul]
  rw [e' a, e' b, e' c]
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem outline_map {n k : ℕ} {x : Fin n → ℝ³} {u : ℝ³} {r : Fin (k + 1) → Fin n} (A : ℝ³ ≃ₗ[ℝ] ℝ³) (h : HasOutline x u r) : HasOutline (fun i => A (x i)) (A u) r := by
  refine ⟨fun e => h.1 (A.map_eq_zero_iff.1 e), fun i => ?_⟩
  obtain ⟨m, h1, h2, h3⟩ := h.2 i
  have key : ∀ v, ⟪LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m, A v⟫ = ⟪m, v⟫ := fun v => by
    rw [LinearMap.adjoint_inner_left]; simp
  exact ⟨LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m, by rw [key, h1], by rw [← map_sub, key, h2], fun j a b => by rw [← map_sub, key]; exact h3 j a b⟩

theorem turn_map {n k : ℕ} (x : Fin n → ℝ³) (r : Fin (k + 3) → Fin n) (A : ℝ³ ≃ₗ[ℝ] ℝ³) : ∃ d : ℝ, ∀ i z, turn (fun i => A (x i)) r i (A z) = d * turn x r i z :=
  ⟨_, fun i z => by simp only [turn, ← map_sub]; exact det3_map (A : ℝ³ →ₗ[ℝ] ℝ³) _ _ _⟩

/-! ### Two outlines -/

theorem pair {n k l : ℕ} {x : Fin n → ℝ³} {r : Fin (k + 3) → Fin n} {r' : Fin (l + 3) → Fin n} {v w : ℝ³} (hr : Function.Injective r) (hr' : Function.Injective r')
    (hv : HasOutline x v r) (h : ∀ i, 0 ≤ turn x r i v * turn x r i w) (h0 : w ≠ 0)
    (hw : w ∈ closure {w' | HasOutline x w' r' ∧ ∀ i, turn x r' i v * turn x r' i w' ≤ 0}) : IsLocallyRupert (univ.image x) := by
  by_contra hL
  have h1 : 0 < ⟪v, w⟫ := (consecutiveCornersOfAnOutline n k x r hr hL w).1 v hv h h0
  have h2 : 0 ≤ ⟪w, -v⟫ := by
    have h3 := (consecutiveCornersOfAnOutline n l x r' hr' hL (-v)).2 w
    refine h3 (closure_mono ?_ hw)
    intro w' hw'
    refine ⟨hw'.1, fun i => ?_⟩
    have := hw'.2 i
    have e : turn x r' i (-v) = -turn x r' i v := by rw [← neg_one_smul ℝ v, turn_smul, neg_one_mul]
    change 0 ≤ turn x r' i w' * turn x r' i (-v)
    rw [e]; linarith
  rw [inner_neg_right, real_inner_comm] at h2
  linarith

theorem _root_.MinimalityExtra.twoOutlinesWithOppositeTurnsAreLocallyRupert : TwoOutlinesWithOppositeTurnsAreLocallyRupert := by
  intro n k l x r r' v w hr hr' b b' hv h h0 hw A
  obtain ⟨d, hd⟩ := turn_map x r A
  obtain ⟨d', hd'⟩ := turn_map x r' A
  refine pair (v := A v) (w := A w) hr hr' (outline_map A hv) (fun i => ?_) (fun e => h0 (A.map_eq_zero_iff.1 e)) ?_
  · rw [hd, hd]
    have := mul_nonneg (mul_self_nonneg d) (h i)
    calc 0 ≤ d * d * (turn x r i v * turn x r i w) := this
      _ = _ := by ring
  · have c : Continuous A := (A : ℝ³ →ₗ[ℝ] ℝ³).continuous_of_finiteDimensional
    refine map_mem_closure c hw fun w' hw' => ⟨outline_map A hw'.1, fun i => ?_⟩
    rw [hd', hd']
    have := mul_nonneg (mul_self_nonneg d') (neg_nonneg.2 (hw'.2 i))
    have e : d' * d' * -(turn x r' i v * turn x r' i w') = -(d' * turn x r' i v * (d' * turn x r' i w')) := by ring
    change 0 ≤ d' * d' * -(turn x r' i v * turn x r' i w') at this
    linarith

/-! ### The example -/

section Example
variable {r l b k d : ℝ}

theorem outline_v (hr0 : 0 < r) (hr : r < 1) (hl0 : 0 < l) (hl : l < 1) (hd0 : 0 ≤ d) (hd : d < 1) :
    HasOutline (foldedBipyramid r l b k d) !₂[0, 1, 0] ![0, 5, 2, 6] := by
  refine ⟨fun e => by simpa using congrArg (fun v : ℝ³ => v 1) e, fun i => ?_⟩
  fin_cases i
  · refine ⟨!₂[-1, 0, 1], ?_, ?_, fun j => ?_⟩
    · simp [FacePlane.in3]
    · simp [FacePlane.in3, foldedBipyramid]
    · fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> linarith
  · refine ⟨!₂[1, 0, 1], ?_, ?_, fun j => ?_⟩
    · simp [FacePlane.in3]
    · simp [FacePlane.in3, foldedBipyramid]
    · fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> linarith
  · refine ⟨!₂[1, 0, -1], ?_, ?_, fun j => ?_⟩
    · simp [FacePlane.in3]
    · simp [FacePlane.in3, foldedBipyramid]
    · fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> linarith
  · refine ⟨!₂[-1, 0, -1], ?_, ?_, fun j => ?_⟩
    · simp [FacePlane.in3]
    · simp [FacePlane.in3, foldedBipyramid]
    · fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> linarith

/-- The view is `(0, 1, c)` with `c = 1 / e`, up to a factor. -/
theorem outline_w (hr0 : 0 < r) (hr : r < 1) (hl0 : 0 < l) (hl : l < 1) (hb : 1 ≤ b) (hd0 : 0 ≤ d) (hk : 1 + d < k) {e : ℝ} (he0 : 0 < e) (he : e < 1) :
    HasOutline (foldedBipyramid r l b k d) !₂[0, e, 1] ![0, 1, 2, 3, 4] := by
  have de : d * e ≤ d := mul_le_of_le_one_right hd0 he.le
  have K : 0 < k - d * e - 1 := by linarith
  have Kr := mul_pos K hr0
  have Kl := mul_pos K hl0
  have Kr' := mul_pos K (sub_pos.2 hr)
  have Kl' := mul_pos K (sub_pos.2 hl)
  have er := mul_pos (sub_pos.2 hr) he0
  have el := mul_pos (sub_pos.2 hl) he0
  have er' := mul_pos (sub_pos.2 hr) (sub_pos.2 he)
  have el' := mul_pos (sub_pos.2 hl) (sub_pos.2 he)
  have br := mul_pos (by linarith : 0 < b + 1) hr0
  have bl := mul_pos (by linarith : 0 < b + 1) hl0
  refine ⟨fun e => by simpa using congrArg (fun v : ℝ³ => v 2) e, fun i => ?_⟩
  fin_cases i
  · refine ⟨!₂[-(k - d * e - 1), 1, -e], ?_, ?_, fun j => ?_⟩
    · simp [FacePlane.in3]
    · simp [FacePlane.in3, foldedBipyramid]; ring
    · fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> linarith only [Kr, Kr', hr0, hb, er, er', Kl', he0, he]
  · refine ⟨!₂[k - d * e - 1, 1, -e], ?_, ?_, fun j => ?_⟩
    · simp [FacePlane.in3]
    · simp [FacePlane.in3, foldedBipyramid]; ring
    · fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> linarith only [Kr, Kr', hr0, hb, er, er', Kl, he0, he]
  · refine ⟨!₂[b + 1, -(1 - r), (1 - r) * e], ?_, ?_, fun j => ?_⟩
    · simp [FacePlane.in3]; ring
    · simp [FacePlane.in3, foldedBipyramid]; ring
    · fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> linarith only [hr0, hb, er, er', Kr', br, bl]
  · refine ⟨!₂[0, -1, e], ?_, ?_, fun j => ?_⟩
    · simp [FacePlane.in3]
    · simp [FacePlane.in3, foldedBipyramid]
    · fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> linarith only [hr0, hb, er, er', Kr, Kr', he, he0]
  · refine ⟨!₂[-(b + 1), -(1 - l), (1 - l) * e], ?_, ?_, fun j => ?_⟩
    · simp [FacePlane.in3]; ring
    · simp [FacePlane.in3, foldedBipyramid]; ring
    · fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> linarith only [hr0, hb, Kl', er, er', br, bl, hl0, el', el]

theorem turns_v (i : Fin 4) : 0 ≤ turn (k := 1) (foldedBipyramid r l b k d) ![0, 5, 2, 6] i !₂[0, 1, 0] * turn (k := 1) (foldedBipyramid r l b k d) ![0, 5, 2, 6] i !₂[0, 1, 1] := by
  fin_cases i <;> simp [turn, foldedBipyramid, det3]

theorem turns_w (hr : r < 1) (hl : l < 1) (hb : 1 ≤ b) (hd0 : 0 ≤ d) (hk : 1 + d < k) {e : ℝ} (he : e < 1) (i : Fin 5) :
    turn (k := 2) (foldedBipyramid r l b k d) ![0, 1, 2, 3, 4] i !₂[0, 1, 0] * turn (k := 2) (foldedBipyramid r l b k d) ![0, 1, 2, 3, 4] i !₂[0, e, 1] ≤ 0 := by
  have de : d * e ≤ d := mul_le_of_le_one_right hd0 he.le
  have kr := mul_pos (by linarith : 0 < k - 1) (sub_pos.2 hr)
  have kl := mul_pos (by linarith : 0 < k - 1) (sub_pos.2 hl)
  have side : ∀ s, s < 1 → 0 < (k - 1) * (1 - s) → d * (1 - s) * (d * (1 - s) * e - (b + 1) - (k - 1) * (1 - s)) ≤ 0 := fun s h1 h2 => by
    have a := mul_nonneg hd0 (sub_pos.2 h1).le
    have := mul_le_of_le_one_right a he.le
    have : d * (1 - s) < (k - 1) * (1 - s) := mul_lt_mul_of_pos_right (by linarith) (sub_pos.2 h1)
    exact mul_nonpos_of_nonneg_of_nonpos a (by linarith)
  fin_cases i
  · have := mul_nonpos_of_nonneg_of_nonpos hd0 (by linarith : d * e - (k - 1) ≤ 0)
    simp [turn, foldedBipyramid, det3]; linarith only [this]
  · have := side r hr kr
    simp [turn, foldedBipyramid, det3]; linarith only [this]
  · simp [turn, foldedBipyramid, det3]
  · simp [turn, foldedBipyramid, det3]
  · have := side l hl kl
    simp [turn, foldedBipyramid, det3]; linarith only [this]

theorem _root_.MinimalityExtra.bipyramidOverAFoldedPentagonIsLocallyRupert : BipyramidOverAFoldedPentagonIsLocallyRupert := by
  intro r l b k d hr0 hr hl0 hl hb hd0 hd hk A
  refine twoOutlinesWithOppositeTurnsAreLocallyRupert 7 1 2 _ ![0, 5, 2, 6] ![0, 1, 2, 3, 4] !₂[0, 1, 0] !₂[0, 1, 1] (by decide) (by decide)
    (outline_v hr0 hr hl0 hl hd0 hd) turns_v (fun e => by simpa using congrArg (fun v : ℝ³ => v 1) e) ?_ A
  have t : Tendsto (fun e : ℝ => (!₂[0, e, 1] : ℝ³)) (𝓝[<] 1) (𝓝 !₂[0, 1, 1]) := by
    have : Continuous fun e : ℝ => (!₂[0, e, 1] : ℝ³) := by fun_prop
    exact (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto t ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with e he
  exact ⟨outline_w hr0 hr hl0 hl hb hd0 hk he.1 he.2, turns_w hr hl hb hd0 hk he.2⟩

end Example

section Member

theorem isOuterNormal {x : Fin 7 → ℝ³} {t : Finset (Fin 7)} {m : ℝ³} (c : ℝ) (h : ∀ j, (j ∈ t → ⟪m, x j⟫ = c) ∧ (j ∉ t → ⟪m, x j⟫ < c)) : IsOuterNormal x t m :=
  fun i hi j => ⟨fun hj => by rw [(h j).1 hj, (h i).1 hi], fun hj => by rw [(h i).1 hi]; exact (h j).2 hj⟩

/-- One of the solids has the ten faces of a bipyramid over a pentagon. -/
theorem member_faces : ∀ t ∈ ({{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}} : Finset (Finset (Fin 7))),
    ∃ m, IsOuterNormal (foldedBipyramid (1 / 2) (1 / 4) 2 2 (1 / 2)) t m := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro t (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · refine ⟨!₂[-3, 1, 4], isOuterNormal 4 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> norm_num
  · refine ⟨!₂[3, 1, 4], isOuterNormal 4 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> norm_num
  · refine ⟨!₂[6, -1, 5], isOuterNormal 5 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> norm_num
  · refine ⟨!₂[0, -1, 2], isOuterNormal 2 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> norm_num
  · refine ⟨!₂[-4, -1, 3], isOuterNormal 3 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> norm_num
  · refine ⟨!₂[-1, 3, -4], isOuterNormal 4 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> norm_num
  · refine ⟨!₂[1, 3, -4], isOuterNormal 4 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> norm_num
  · refine ⟨!₂[6, -1, -5], isOuterNormal 5 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> norm_num
  · refine ⟨!₂[0, -1, -2], isOuterNormal 2 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> norm_num
  · refine ⟨!₂[-4, -1, -3], isOuterNormal 3 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, foldedBipyramid] <;> norm_num

/-- The pentagon of this solid is not flat. -/
theorem member_not_flat : let x := foldedBipyramid (1 / 2) (1 / 4) 2 2 (1 / 2)
    det3 (x 1 - x 0) (x 2 - x 0) (x 3 - x 0) ≠ 0 := by
  simp [foldedBipyramid, det3]; norm_num

end Member

end MinimalityExtra.PairOfOutlines
