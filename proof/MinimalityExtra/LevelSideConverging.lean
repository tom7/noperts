module

public import MinimalityExtra.LevelLine
public import MinimalityExtra.LevelWideAngle

/-!
# A level side of the shadow whose neighbors come together

Proof of `LevelSideWithConvergingNeighborsIsLocallyRupert`, from `levelLineOfRimIsLocallyRupert`.

- `at_one`, `at_zero`: The level line at one end of the side, when this end is between the other end and all other corners.
- `strict_heights`: Tilt the view about the side, such that no other corner is level with it.
- `of_strict`: Tilt the view such that one end of the side gets lower. The sign of the tilt is chosen by the third order determinant.
- `det_of_acute`: If both angles are acute, the sides come together. So the pentagon with two acute angles is a special case.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.LevelSideConverging

open _root_.MinimalityExtra.LeverPentagon (Ccw ccw_or)
open _root_.MinimalityExtra.LevelWideAngle (one_ne two_ne neg_ne two_eq strict sides meet)

local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring))

theorem small {A : ℝ} (h : 0 < A) (B : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < A + ε * B := by
  have : ContinuousAt (fun ε : ℝ => A + ε * B) 0 := by fun_prop
  exact nhdsWithin_le_nhds (this.eventually (lt_mem_nhds (by simpa using h)))

theorem det_swap (a b c u : ℝ³) : det3 a (b - c) u = -det3 a (c - b) u := by coords

theorem det_view (a b u : ℝ³) : det3 a b (-u) = -det3 a b u := by coords

theorem det_shift (a b c u : ℝ³) : det3 (b - a) (c - a) u = det3 (b - a) (c - b) u := by coords

theorem det_tilt (a b u w : ℝ³) (ε : ℝ) : det3 a b (u + ε • w) = det3 a b u + ε * det3 a b w := by coords

theorem height_tilt (σ : ℝ) (a u w : ℝ³) (ε : ℝ) : σ * ⟪u + ε • w, a⟫ = σ * ⟪u, a⟫ + ε * (σ * ⟪w, a⟫) := by coords

variable {k : ℕ} {V : Finset ℝ³} {y : ZMod (k + 3) → ℝ³} {u : ℝ³} {σ : ℝ}

theorem strict_tilt (hV : ∀ m, IsStrictSide V (y m) (y (m + 1)) u) (w : ℝ³) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m, IsStrictSide V (y m) (y (m + 1)) (u + ε • w) := by
  refine eventually_all.2 fun m => (eventually_all_finset V).2 fun v hv => ?_
  by_cases h1 : v = y m
  · exact .of_forall fun _ h => absurd h1 h
  by_cases h2 : v = y (m + 1)
  · exact .of_forall fun _ _ h => absurd h2 h
  filter_upwards [small (hV m v hv h1 h2) (det3 (y (m + 1) - y m) (v - y m) w)] with ε h _ _
  rwa [det_tilt]

/-! ### The indices -/

theorem cast_inj {i j : ℕ} (hi : i < k + 3) (hj : j < k + 3) (h : (i : ZMod (k + 3)) = j) : i = j := by
  have := (ZMod.natCast_eq_natCast_iff' i j (k + 3)).1 h
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

theorem cast_top : ((k + 3 : ℕ) : ZMod (k + 3)) = 0 := ZMod.natCast_self _

theorem cast_last : ((k + 2 : ℕ) : ZMod (k + 3)) = -1 :=
  eq_neg_of_add_eq_zero_left (by rw [← cast_top (k := k)]; push_cast; ring)

theorem cast_ne_zero {i : ℕ} (h0 : 1 ≤ i) (hi : i < k + 3) : (i : ZMod (k + 3)) ≠ 0 := fun h => by
  have := cast_inj (k := k) (j := 0) hi (by omega) (by simpa using h); omega

theorem cast_ne_one {i : ℕ} (h0 : 2 ≤ i) (hi : i < k + 3) : (i : ZMod (k + 3)) ≠ 1 := fun h => by
  have := cast_inj (k := k) (j := 1) hi (by omega) (by simpa using h); omega

/-! ### The level line at one end -/

/-- The end `y 1` is between `y 0` and all other corners. -/
theorem at_one (hy : ∀ i, y i ∈ V) (inj : Function.Injective y) (hV : ∀ m, IsStrictSide V (y m) (y (m + 1)) u)
    (h0 : σ * ⟪u, y 0 - y 1⟫ < 0) (hh : ∀ i, i ≠ 0 → i ≠ 1 → 0 < σ * ⟪u, y i - y 1⟫)
    (D : 0 ≤ det3 (y (1 + 1) - y 1) (y 0 - y (-1)) u) : IsLocallyRupert V := by
  have e1 : ((k + 1 : ℕ) : ZMod (k + 3)) + 1 = -1 := by rw [← cast_last]; push_cast; ring
  have e2 : ((k + 2 : ℕ) : ZMod (k + 3)) + 1 = 0 := by rw [cast_last, neg_add_cancel]
  have c0 : (-1 : ZMod (k + 3)) + 1 = 0 := neg_add_cancel 1
  refine levelLineOfRimIsLocallyRupert V u (-σ) (k + 3) (k + 1) (fun i => y ((i : ZMod (k + 3)) + 1)) (by omega) (by omega) ?_
    (fun i _ => hy _) (fun i hi j hj h => cast_inj hi hj (add_right_cancel (inj h))) (fun i _ v hv h1 h2 => ?_) (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) ?_ ?_
  · simp only [cast_top, Nat.cast_zero]
  · simp only [Nat.cast_add, Nat.cast_one] at h2 ⊢
    exact hV _ v hv h1 h2
  · have a := hh ((i : ZMod (k + 3)) + 1)
      (fun h => cast_ne_zero (k := k) (i := i + 1) (by omega) (by omega) (by push_cast; exact h))
      (fun h => cast_ne_zero (k := k) h1 (by omega) (by simpa using h))
    simp only [Nat.cast_zero, zero_add]
    linarith
  · obtain rfl : i = k + 2 := by omega
    simp only [e2, Nat.cast_zero, zero_add]
    linarith
  · simp only [show k + 1 + 1 = k + 2 from rfl, e1, e2, Nat.cast_zero, Nat.cast_one, zero_add]
    refine (le_of_eq ?_).trans (neg_nonpos.2 D); coords
  · simp only [show k + 1 + 1 = k + 2 from rfl, show k + 3 - 1 = k + 2 from rfl, e1, e2, Nat.cast_zero, zero_add]
    have s := hV (-1) (y 1) (hy 1) (inj.ne neg_ne.symm) (inj.ne (by rw [c0]; exact one_ne))
    rw [c0] at s
    refine (le_of_eq ?_).trans (neg_nonpos.2 s.le); coords

/-- The end `y 0` is between `y 1` and all other corners. -/
theorem at_zero (hy : ∀ i, y i ∈ V) (inj : Function.Injective y) (hV : ∀ m, IsStrictSide V (y m) (y (m + 1)) u)
    (h0 : σ * ⟪u, y 1 - y 0⟫ < 0) (hh : ∀ i, i ≠ 0 → i ≠ 1 → 0 < σ * ⟪u, y i - y 0⟫)
    (D : 0 ≤ det3 (y (1 + 1) - y 1) (y 0 - y (-1)) u) : IsLocallyRupert V := by
  refine levelLineOfRimIsLocallyRupert V u σ (k + 3) 1 (fun i => y (i : ZMod (k + 3))) le_rfl (by omega) ?_
    (fun i _ => hy _) (fun i hi j hj h => cast_inj hi hj (inj h)) (fun i _ v hv h1 h2 => ?_) (fun i h1 h2 => ?_) (fun i h1 h2 => ?_) ?_ ?_
  · simp only [cast_top, Nat.cast_zero]
  · simp only [Nat.cast_add, Nat.cast_one] at h2 ⊢
    exact hV _ v hv h1 h2
  · obtain rfl : i = 1 := by omega
    simpa using h0
  · simpa using hh i (cast_ne_zero (by omega) h2) (cast_ne_one h1 h2)
  · simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    have s := hV 1 (y 0) (hy 0) (inj.ne one_ne.symm) (inj.ne two_ne.symm)
    refine (le_of_eq ?_).trans (neg_nonpos.2 s.le); coords
  · simp only [show k + 3 - 1 = k + 2 from rfl, cast_last, Nat.cast_zero]
    simp only [Nat.cast_add, Nat.cast_one]
    refine (le_of_eq ?_).trans (neg_nonpos.2 D); coords

/-! ### The two tilts -/

theorem of_strict (hσ : σ = 1 ∨ σ = -1) (hy : ∀ i, y i ∈ V) (inj : Function.Injective y) (hV : ∀ m, IsStrictSide V (y m) (y (m + 1)) u)
    (h1 : ⟪u, y 1 - y 0⟫ = 0) (hh : ∀ i, i ≠ 0 → i ≠ 1 → 0 < σ * ⟪u, y i - y 0⟫)
    (D : 0 ≤ det3 (y (1 + 1) - y 1) (y 0 - y (-1)) u) : IsLocallyRupert V := by
  have pos : 0 < ⟪y 1 - y 0, y 1 - y 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (inj.ne one_ne))
  obtain ⟨s, hs, hd⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ s * det3 (y (1 + 1) - y 1) (y 0 - y (-1)) (σ • (y 1 - y 0)) := by
    rcases le_total 0 (det3 (y (1 + 1) - y 1) (y 0 - y (-1)) (σ • (y 1 - y 0))) with h | h
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have all : ∀ j : ZMod (k + 3), ⟪u, y j - y 0⟫ = 0 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, i ≠ 0 → i ≠ 1 →
      0 < σ * ⟪u + ε • (s • σ • (y 1 - y 0)), y i - y j⟫ := fun j hj => by
    refine eventually_all.2 fun i => ?_
    by_cases i0 : i = 0
    · exact .of_forall fun _ h => absurd i0 h
    by_cases i1 : i = 1
    · exact .of_forall fun _ _ h => absurd i1 h
    have a : 0 < σ * ⟪u, y i - y j⟫ := by
      have := hh i i0 i1
      rwa [← sub_sub_sub_cancel_right (y i) (y j) (y 0), inner_sub_right, hj, sub_zero]
    filter_upwards [small a (σ * ⟪s • σ • (y 1 - y 0), y i - y j⟫)] with ε h _ _
    rwa [height_tilt]
  have dir : ∀ ε : ℝ, σ * ⟪u + ε • (s • σ • (y 1 - y 0)), y 1 - y 0⟫ = ε * s * ⟪y 1 - y 0, y 1 - y 0⟫ := fun ε => by
    rw [height_tilt, h1, real_inner_smul_left, real_inner_smul_left]
    linear_combination ε * s * ⟪y 1 - y 0, y 1 - y 0⟫ * hσ2
  obtain ⟨ε, h3, h4, h5, hε⟩ := ((strict_tilt hV (s • σ • (y 1 - y 0))).and ((all 0 (by simp)).and ((all 1 h1).and self_mem_nhdsWithin))).exists
  replace hε : 0 < ε := hε
  have D' : 0 ≤ det3 (y (1 + 1) - y 1) (y 0 - y (-1)) (u + ε • (s • σ • (y 1 - y 0))) := by
    rw [det_tilt]
    refine add_nonneg D (mul_nonneg hε.le (hd.trans_eq ?_)); coords
  have p := mul_pos hε pos
  rcases hs with rfl | rfl
  · refine at_one hy inj h3 ?_ h5 D'
    rw [← neg_sub (y 1) (y 0), inner_neg_right, mul_neg, dir]; linarith
  · refine at_zero hy inj h3 ?_ h4 D'
    rw [dir]; linarith

/-- If other corners are level with the side, tilt the view about the side. -/
theorem strict_heights (hσ : σ = 1 ∨ σ = -1) (hy : ∀ i, y i ∈ V) (inj : Function.Injective y) (hV : ∀ m, IsStrictSide V (y m) (y (m + 1)) u)
    (h1 : ⟪u, y 1 - y 0⟫ = 0) (hh : ∀ i, 0 ≤ σ * ⟪u, y i - y 0⟫)
    (D : 0 < det3 (y (1 + 1) - y 1) (y 0 - y (-1)) u) : IsLocallyRupert V := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨ε, h3, h4, hε⟩ := ((strict_tilt hV (σ • cross u (y 1 - y 0))).and
    ((small D (det3 (y (1 + 1) - y 1) (y 0 - y (-1)) (σ • cross u (y 1 - y 0)))).and self_mem_nhdsWithin)).exists
  replace hε : 0 < ε := hε
  refine of_strict (u := u + ε • σ • cross u (y 1 - y 0)) hσ hy inj h3 ?_ (fun i i0 i1 => ?_) (by rw [det_tilt]; exact h4.le)
  · rw [← h1]; coords
  · have s := hV 0 (y i) (hy i) (inj.ne i0) (inj.ne (by rwa [zero_add]))
    rw [zero_add] at s
    have e : σ * ⟪σ • cross u (y 1 - y 0), y i - y 0⟫ = det3 (y 1 - y 0) (y i - y 0) u := by
      rw [LevelLine.det_eq_inner, real_inner_smul_left, ← mul_assoc, hσ2, one_mul]
    rw [height_tilt, e]
    exact add_pos_of_nonneg_of_pos (hh i) (mul_pos hε s)

/-! ### Both directions of the view -/

variable {n : ℕ} {x : Fin n → ℝ³} {r : Fin (k + 3) → Fin n}

theorem injective (hr : Function.Injective r) (hc : Ccw x u r) : Function.Injective (fun i : ZMod (k + 3) => x (r i)) := by
  intro i j e
  by_contra h
  have z : ∀ v : ℝ³, det3 v 0 u = 0 := fun v => by simp [det3]
  by_cases h1 : j = i + 1
  · have := sides (k := k) hr hc j i h fun h2 => LevelWideAngle.ne2 i (by rw [← h1]; exact h2)
    rw [show x (r i) = x (r j) from e, sub_self, z] at this
    exact lt_irrefl _ this
  · have := sides (k := k) hr hc i j (Ne.symm h) h1
    rw [show x (r i) = x (r j) from e, sub_self, z] at this
    exact lt_irrefl _ this

theorem ccw (hr : Function.Injective r) (hc : Ccw x u r) (h1 : ⟪u, x (r 1) - x (r 0)⟫ = 0)
    (hh : (∀ i, ⟪u, x (r i) - x (r 0)⟫ ≤ 0) ∨ ∀ i, 0 ≤ ⟪u, x (r i) - x (r 0)⟫)
    (hm : 0 < det3 (x (r 2) - x (r 1)) (x (r 0) - x (r (-1))) u ∨
      det3 (x (r 2) - x (r 1)) (x (r (-1)) - x (r 0)) u = 0 ∧ ∀ i, i ≠ 0 → i ≠ 1 → ⟪u, x (r i) - x (r 0)⟫ ≠ 0) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨σ, hσ, hh⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i, 0 ≤ σ * ⟪u, x (r i) - x (r 0)⟫ := by
    rcases hh with h | h
    · exact ⟨-1, .inr rfl, fun i => by linarith [h i]⟩
    · exact ⟨1, .inl rfl, fun i => by linarith [h i]⟩
  have hy : ∀ i : ZMod (k + 3), x (r i) ∈ univ.image x := fun i => mem_image_of_mem _ (mem_univ _)
  rw [two_eq] at hm
  rcases hm with D | ⟨D, hn⟩
  · exact strict_heights (k := k) (y := fun i => x (r i)) hσ hy (injective hr hc) (strict hc) h1 hh D
  · refine of_strict (k := k) (y := fun i => x (r i)) hσ hy (injective hr hc) (strict hc) h1 (fun i i0 i1 => (hh i).lt_of_ne' ?_)
      ((det_swap _ _ _ _).trans (neg_eq_zero.2 D)).ge
    exact mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) (hn i i0 i1)

theorem flip (hh : (∀ i, ⟪u, x (r i) - x (r 0)⟫ ≤ 0) ∨ ∀ i, 0 ≤ ⟪u, x (r i) - x (r 0)⟫) :
    (∀ i, ⟪-u, x (r i) - x (r 0)⟫ ≤ 0) ∨ ∀ i, 0 ≤ ⟪-u, x (r i) - x (r 0)⟫ := by
  simp only [inner_neg_left, neg_nonneg, Left.neg_nonpos_iff]; exact hh.symm

theorem _root_.MinimalityExtra.levelSideWithConvergingNeighborsIsLocallyRupert : LevelSideWithConvergingNeighborsIsLocallyRupert := by
  intro n k x u r hr ho h1 hh hm
  rcases ccw_or (by omega) hr ho with hc | hc
  · refine ccw hr hc h1 hh (hm.imp_left ?_)
    rintro ⟨s, t, c, hs, e⟩
    have S1 := sides (k := k) hr hc 1 0 one_ne.symm two_ne.symm
    rw [two_eq] at e ⊢
    exact meet hs e S1
  · refine ccw hr hc (by rw [inner_neg_left, h1, neg_zero]) (flip hh) (hm.imp ?_ ?_)
    · rintro ⟨s, t, c, hs, e⟩
      have S1 := sides (k := k) hr hc 1 0 one_ne.symm two_ne.symm
      rw [two_eq] at e ⊢
      exact meet (w := -c) hs (by rw [e, neg_smul_neg]) S1
    · rintro ⟨D, hn⟩
      exact ⟨by rw [det_view, D, neg_zero], fun i i0 i1 => by rw [inner_neg_left]; exact neg_ne_zero.2 (hn i i0 i1)⟩

/-! ### Two acute angles -/

theorem det_of_acute {a b c d u : ℝ³} (hl : ⟪u, b - a⟫ = 0) (h1 : 0 < det3 (b - a) (c - b) u) (h2 : 0 < det3 (b - a) (d - a) u)
    (h3 : ⟪b - a, c - b⟫ < 0) (h4 : 0 < ⟪b - a, d - a⟫) : 0 < det3 (c - b) (a - d) u := by
  have e : ⟪b - a, b - a⟫ * det3 (c - b) (a - d) u = det3 (b - a) (c - b) u * ⟪b - a, d - a⟫ - ⟪b - a, c - b⟫ * det3 (b - a) (d - a) u
      - ⟪u, b - a⟫ * det3 (b - a) (c - b) (d - a) := by coords
  rw [hl, zero_mul, sub_zero] at e
  exact pos_of_mul_pos_right (by rw [e]; linarith [mul_pos h1 h4, mul_neg_of_neg_of_pos h3 h2]) real_inner_self_nonneg

/-- A level side with two acute angles, for any number of corners. -/
theorem acute (hr : Function.Injective r) (ho : HasOutline x u r) (h1 : ⟪u, x (r 1) - x (r 0)⟫ = 0)
    (hh : (∀ i, ⟪u, x (r i) - x (r 0)⟫ ≤ 0) ∨ ∀ i, 0 ≤ ⟪u, x (r i) - x (r 0)⟫)
    (h2 : ⟪x (r 1) - x (r 0), x (r 2) - x (r 1)⟫ < 0) (h3 : 0 < ⟪x (r 1) - x (r 0), x (r (-1)) - x (r 0)⟫) :
    IsLocallyRupert (univ.image x) := by
  have key : ∀ w : ℝ³, ⟪w, x (r 1) - x (r 0)⟫ = 0 → Ccw x w r → 0 < det3 (x (r 2) - x (r 1)) (x (r 0) - x (r (-1))) w := fun w hw hc => by
    have a := sides (k := k) hr hc 0 (1 + 1) two_ne (by rw [zero_add]; exact fun e => one_ne (k := k) (by simpa using e))
    have b := sides (k := k) hr hc 0 (-1) (neg_ne_zero.2 one_ne) (by rw [zero_add]; exact neg_ne)
    rw [zero_add] at a b
    rw [two_eq] at h2 ⊢
    exact det_of_acute hw (a.trans_eq (det_shift _ _ _ _)) b h2 h3
  rcases ccw_or (by omega) hr ho with hc | hc
  · exact ccw hr hc h1 hh (.inl (key u h1 hc))
  · have h1' : ⟪-u, x (r 1) - x (r 0)⟫ = 0 := by rw [inner_neg_left, h1, neg_zero]
    exact ccw hr hc h1' (flip hh) (.inl (key _ h1' hc))

/-- `PentagonWithLevelSideAndAcuteAnglesIsLocallyRupert` is a special case. -/
example : PentagonWithLevelSideAndAcuteAnglesIsLocallyRupert := fun _ _ _ hr ho h1 hh h2 h3 => acute (k := 2) hr ho h1 hh.symm h2 h3

/-- The case of `ShadowWithLevelChordIsLocallyRupert` where the chord is a side. -/
example (hr : Function.Injective r) (ho : HasOutline x u r) (h1 : ⟪u, x (r 1) - x (r 0)⟫ = 0)
    (hf : ∀ i, 1 ≤ i → ⟪x (r 1) - x (r 0), x (r (i + 1)) - x (r i)⟫ < 0)
    (hh : (∀ i, ⟪u, x (r i) - x (r 0)⟫ ≤ 0) ∨ ∀ i, 0 ≤ ⟪u, x (r i) - x (r 0)⟫) : IsLocallyRupert (univ.image x) := by
  refine acute hr ho h1 hh (by have := hf 1 le_rfl; rwa [show (1 + 1 : Fin (k + 3)) = 2 from two_eq.symm] at this) ?_
  have z := hf (-1) (Fin.one_le_of_ne_zero (neg_ne_zero.2 (one_ne (k := k))))
  have c0 : x (r (-1 + 1)) = x (r 0) := congrArg (fun i => x (r i)) (neg_add_cancel (G := ZMod (k + 3)) 1)
  have : ⟪x (r 1) - x (r 0), x (r 0) - x (r (-1))⟫ < 0 :=
    lt_of_eq_of_lt (congrArg (fun p => ⟪x (r 1) - x (r 0), p - x (r (-1))⟫) c0.symm) z
  rw [← neg_sub (x (r (-1))) (x (r 0)), inner_neg_right] at this
  linarith

/-- The local part of `LevelSideWithWideAngleIsFree`: The wide angle is not used. -/
example (hr : Function.Injective r) (ho : HasOutline x u r) (h1 : ⟪u, x (r 1) - x (r 0)⟫ = 0)
    (hh : (∀ i, i ≠ 0 → i ≠ 1 → ⟪u, x (r i) - x (r 0)⟫ < 0) ∨ ∀ i, i ≠ 0 → i ≠ 1 → 0 < ⟪u, x (r i) - x (r 0)⟫)
    (hm : (∃ s t c : ℝ, 0 < s ∧ x (r 0) + s • (x (r (-1)) - x (r 0)) = x (r 1) + t • (x (r 2) - x (r 1)) + c • u) ∨
      det3 (x (r 2) - x (r 1)) (x (r (-1)) - x (r 0)) u = 0) : IsLocallyRupert (univ.image x) := by
  refine levelSideWithConvergingNeighborsIsLocallyRupert n k x u r hr ho h1 (hh.imp ?_ ?_) (hm.imp_right fun D => ⟨D, fun i i0 i1 => ?_⟩)
  · intro h i
    by_cases i0 : i = 0
    · simp [i0]
    by_cases i1 : i = 1
    · rw [i1, h1]
    exact (h i i0 i1).le
  · intro h i
    by_cases i0 : i = 0
    · simp [i0]
    by_cases i1 : i = 1
    · rw [i1, h1]
    exact (h i i0 i1).le
  · rcases hh with h | h
    exacts [(h i i0 i1).ne, (h i i0 i1).ne']

/-- An example with two right angles. `LevelSideWithWideAngleIsFree`, `LevelSideBetweenParallelSidesIsFree` and `ShadowWithLevelChordIsLocallyRupert` do not apply to this side. -/
example : IsLocallyRupert (univ.image ![!₂[(0 : ℝ), 0, 0], !₂[4, 0, 0], !₂[4, 3, -2], !₂[2, 5, -1], !₂[0, 3, -2], !₂[2, 2, -6]]) := by
  refine levelSideWithConvergingNeighborsIsLocallyRupert 6 2 _ !₂[0, 0, 1] ![0, 1, 2, 3, 4] (by decide) ⟨?_, fun i => ?_⟩ ?_ (.inl fun i => ?_)
    (.inr ⟨?_, fun i i0 i1 => ?_⟩)
  · intro h
    simpa using congrArg (fun v : ℝ³ => v 2) h
  · refine ⟨![!₂[0, -1, 0], !₂[1, 0, 0], !₂[1, 1, 0], !₂[-1, 1, 0], !₂[-1, 0, 0]] i, ?_, ?_, fun j j1 j2 => ?_⟩
    · fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three]
    · fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl j1
        | exact absurd rfl j2
        | (simp [PiLp.inner_apply, Fin.sum_univ_three]; done)
        | (simp [PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three]
  · simp [det3, show (-1 : Fin 5) = 4 from rfl]
  · fin_cases i <;> first | exact absurd rfl i0 | exact absurd rfl i1 | simp [PiLp.inner_apply, Fin.sum_univ_three]

end MinimalityExtra.LevelSideConverging
