module

public import TriTet6.TriTet6Lift
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# The heights

The heights of the vertices along a unit vector satisfy one quadratic identity,
`Heights.energy`. We scale them by `2/√3`, or by `-2/√3`. Then two vertices of one group
whose heights differ by less than 1 have a long lift, and all heights
are in an interval of length 2. The sums of the heights of a group and of their
squares do not depend on the order, so the identity also holds for the sorted
heights `a < b < c` of the triangle and `d < e < f < g` of the tetrahedron. All
bounds in this file follow from it.
-/

@[expose] public section

namespace TriTet6

open scoped Matrix

/-! ## Sorted heights -/

/-- Sum of the squared centered heights of the triangle. -/
noncomputable def energyT (a b c : ℝ) : ℝ := a ^ 2 + b ^ 2 + c ^ 2 - (a + b + c) ^ 2 / 3

/-- Sum of the squared centered heights of the tetrahedron. -/
noncomputable def energyB (d e f g : ℝ) : ℝ :=
  d ^ 2 + e ^ 2 + f ^ 2 + g ^ 2 - (d + e + f + g) ^ 2 / 4

/-- Sorted heights of the two groups, with the identity `energy` for a unit vector. -/
structure Heights (a b c d e f g : ℝ) : Prop where
  ab : a < b
  bc : b < c
  de : d < e
  ef : e < f
  fg : f < g
  energy : energyT a b c + energyB d e f g +
    147/2 * ((d + e + f + g) / 4 - (a + b + c) / 3) ^ 2 = 2

/-- Labels sorted by their heights, `a, b, c` in the triangle and `d, e, f, g` in
the tetrahedron. -/
structure Sorted (H : Fin 7 → ℝ) (a b c d e f g : Fin 7) : Prop where
  sab : Same a b
  sbc : Same b c
  sde : Same d e
  sef : Same e f
  sfg : Same f g
  opp : ¬ Same b e
  heights : Heights (H a) (H b) (H c) (H d) (H e) (H f) (H g)

theorem Heights.neg {a b c d e f g : ℝ} (h : Heights a b c d e f g) :
    Heights (-c) (-b) (-a) (-g) (-f) (-e) (-d) where
  ab := neg_lt_neg h.bc
  bc := neg_lt_neg h.ab
  de := neg_lt_neg h.fg
  ef := neg_lt_neg h.ef
  fg := neg_lt_neg h.de
  energy := by
    have := h.energy
    unfold energyT energyB at *
    linear_combination this

theorem Sorted.neg {H : Fin 7 → ℝ} {a b c d e f g : Fin 7} (h : Sorted H a b c d e f g) :
    Sorted (fun i => -H i) c b a g f e d where
  sab := h.sbc.symm
  sbc := h.sab.symm
  sde := h.sfg.symm
  sef := h.sef.symm
  sfg := h.sde.symm
  opp := fun o => h.opp (o.trans h.sef.symm)
  heights := h.heights.neg

/-- The identity for the labels in their original order. -/
theorem energy {u : Fin 6 → ℝ} (unit : u ⬝ᵥ u = 1) {s : ℝ} (hs : s ^ 2 = 4/3) :
    let H := fun i => s * height u i
    energyT (H 0) (H 1) (H 2) + energyB (H 3) (H 4) (H 5) (H 6) +
      147/2 * ((H 3 + H 4 + H 5 + H 6) / 4 - (H 0 + H 1 + H 2) / 3) ^ 2 = 2 := by
  intro H
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have raw : energyT (height u 0) (height u 1) (height u 2) +
      energyB (height u 3) (height u 4) (height u 5) (height u 6) +
      147/2 * ((height u 3 + height u 4 + height u 5 + height u 6) / 4 -
        (height u 0 + height u 1 + height u 2) / 3) ^ 2 = 3/2 := by
    simp only [dotProduct, Fin.sum_univ_six] at unit
    simp only [height, vertex, dotProduct, Fin.sum_univ_six, energyT, energyB]
    simp
    linear_combination 3/2 * unit + (u 1 ^ 2 / 2) * h3 +
      ((u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2) / 4) * h6
  simp only [H, energyT, energyB] at raw ⊢
  linear_combination s ^ 2 * raw + 3/2 * hs

theorem exists_sorted {u : Fin 6 → ℝ} (unit : u ⬝ᵥ u = 1) {s : ℝ} (hs : s ^ 2 = 4/3)
    (ties : ∀ i j : Fin 7, i ≠ j → Same i j → height u i ≠ height u j) :
    ∃ a b c d e f g : Fin 7, Sorted (fun i => s * height u i) a b c d e f g := by
  have s0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  let H : Fin 7 → ℝ := fun i => s * height u i
  have inj {i j : Fin 7} (sm : Same i j) (h : H i = H j) : i = j := by
    by_contra ne
    exact ties i j ne sm (mul_left_cancel₀ s0 h)
  let t : Fin 3 → Fin 7 := ![0, 1, 2]
  let b : Fin 4 → Fin 7 := ![3, 4, 5, 6]
  have ts : ∀ i j, Same (t i) (t j) := by decide
  have bs : ∀ i j, Same (b i) (b j) := by decide
  have tb : ∀ i j, ¬ Same (t i) (b j) := by decide
  have ti : Function.Injective t := by decide
  have bi : Function.Injective b := by decide
  let p := Tuple.sort (H ∘ t)
  let q := Tuple.sort (H ∘ b)
  have hp : StrictMono ((H ∘ t) ∘ p) := (Tuple.monotone_sort _).strictMono_of_injective
    fun i j h => p.injective (ti (inj (ts _ _) h))
  have hq : StrictMono ((H ∘ b) ∘ q) := (Tuple.monotone_sort _).strictMono_of_injective
    fun i j h => q.injective (bi (inj (bs _ _) h))
  -- The sums over the sorted labels.
  have t1 := Equiv.sum_comp p fun i => H (t i)
  have t2 := Equiv.sum_comp p fun i => H (t i) ^ 2
  have b1 := Equiv.sum_comp q fun i => H (b i)
  have b2 := Equiv.sum_comp q fun i => H (b i) ^ 2
  simp only [Fin.sum_univ_three] at t1 t2
  simp only [Fin.sum_univ_four] at b1 b2
  have en := energy unit hs
  refine ⟨t (p 0), t (p 1), t (p 2), b (q 0), b (q 1), b (q 2), b (q 3), ts _ _, ts _ _, bs _ _,
    bs _ _, bs _ _, tb _ _, hp (by decide), hp (by decide), hq (by decide), hq (by decide),
    hq (by decide), ?_⟩
  change energyT (H 0) (H 1) (H 2) + energyB (H 3) (H 4) (H 5) (H 6) +
    147/2 * ((H 3 + H 4 + H 5 + H 6) / 4 - (H 0 + H 1 + H 2) / 3) ^ 2 = 2 at en
  change H (t (p 0)) + H (t (p 1)) + H (t (p 2)) = H 0 + H 1 + H 2 at t1
  change H (t (p 0)) ^ 2 + H (t (p 1)) ^ 2 + H (t (p 2)) ^ 2 = H 0 ^ 2 + H 1 ^ 2 + H 2 ^ 2 at t2
  change H (b (q 0)) + H (b (q 1)) + H (b (q 2)) + H (b (q 3)) = H 3 + H 4 + H 5 + H 6 at b1
  change H (b (q 0)) ^ 2 + H (b (q 1)) ^ 2 + H (b (q 2)) ^ 2 + H (b (q 3)) ^ 2 =
    H 3 ^ 2 + H 4 ^ 2 + H 5 ^ 2 + H 6 ^ 2 at b2
  change energyT (H _) (H _) (H _) + energyB (H _) (H _) (H _) (H _) +
    147/2 * ((H _ + H _ + H _ + H _) / 4 - (H _ + H _ + H _) / 3) ^ 2 = 2
  unfold energyT energyB at en ⊢
  rw [t1, t2, b1, b2]
  exact en

/-! ## Bounds -/

theorem energyT_gaps (a b c : ℝ) :
    energyT a b c = 2/3 * ((b - a) ^ 2 + (b - a) * (c - b) + (c - b) ^ 2) := by
  unfold energyT
  ring

theorem energyB_gaps (d e f g : ℝ) : energyB d e f g =
    (f - e) ^ 2 + (f - e) * ((e - d) + (g - f)) +
      (3 * (e - d) ^ 2 + 2 * (e - d) * (g - f) + 3 * (g - f) ^ 2) / 4 := by
  unfold energyB
  ring

/-- Cauchy's inequality for a sum of three terms. -/
theorem cauchy {α β p q D : ℝ} (ha : 0 < α) (hb : 0 < β) :
    (p + q + D) ^ 2 ≤ (α + β + 2/147) * (p ^ 2 / α + q ^ 2 / β + 147/2 * D ^ 2) := by
  have e : (α + β + 2/147) * (p ^ 2 / α + q ^ 2 / β + 147/2 * D ^ 2) - (p + q + D) ^ 2 =
      α * β * (p / α - q / β) ^ 2 + α * (2/147) * (p / α - 147/2 * D) ^ 2 +
        β * (2/147) * (q / β - 147/2 * D) ^ 2 := by
    field_simp
    ring
  have : 0 ≤ α * β * (p / α - q / β) ^ 2 + α * (2/147) * (p / α - 147/2 * D) ^ 2 +
      β * (2/147) * (q / β - 147/2 * D) ^ 2 := by positivity
  linarith

/-- The difference of two centered heights `p`, `q` of different groups, whose
centers differ by `D`. -/
theorem mixed_le {α β p q D s r t : ℝ} (ha : 0 < α) (hb : 0 < β) (hp : p ^ 2 ≤ α * s)
    (hq : q ^ 2 ≤ β * r) (h : s + r + 147/2 * D ^ 2 ≤ t) :
    (p + q + D) ^ 2 ≤ (α + β + 2/147) * t := by
  have p' : p ^ 2 / α ≤ s := (div_le_iff₀' ha).mpr hp
  have q' : q ^ 2 / β ≤ r := (div_le_iff₀' hb).mpr hq
  exact (cauchy ha hb).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

namespace Heights

variable {a b c d e f g : ℝ} (h : Heights a b c d e f g)
include h

theorem gaps_pos : 0 < b - a ∧ 0 < c - b ∧ 0 < e - d ∧ 0 < f - e ∧ 0 < g - f :=
  ⟨sub_pos.mpr h.ab, sub_pos.mpr h.bc, sub_pos.mpr h.de, sub_pos.mpr h.ef, sub_pos.mpr h.fg⟩

/-- Two gaps in one group cannot both be long. -/
theorem short : (b - a < 1 ∨ c - b < 1) ∧ (e - d < 1 ∨ f - e < 1) ∧ (f - e < 1 ∨ g - f < 1) ∧
    (e - d < 1 ∨ g - f < 1) := by
  obtain ⟨x, y, l, m, r⟩ := h.gaps_pos
  have en := h.energy
  rw [energyT_gaps, energyB_gaps] at en
  have D := sq_nonneg ((d + e + f + g) / 4 - (a + b + c) / 3)
  have xy := mul_pos x y
  have ml := mul_pos m l
  have mr := mul_pos m r
  have lr := mul_pos l r
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra! w <;> obtain ⟨u, v⟩ := w <;>
    nlinarith [mul_le_mul u v zero_le_one (by linarith), pow_pos x 2, pow_pos y 2, pow_pos l 2,
      pow_pos m 2, pow_pos r 2]

/-- A middle label and another one in its group. -/
theorem middle_same : (b - a) ^ 2 ≤ 3 ∧ (e - d) ^ 2 ≤ 3 ∧ (f - e) ^ 2 ≤ 3 ∧ (g - e) ^ 2 ≤ 3 := by
  obtain ⟨x, y, l, m, r⟩ := h.gaps_pos
  have en := h.energy
  rw [energyT_gaps, energyB_gaps] at en
  have D := sq_nonneg ((d + e + f + g) / 4 - (a + b + c) / 3)
  have xy := mul_pos x y
  have ml := mul_pos m l
  have mr := mul_pos m r
  have lr := mul_pos l r
  have sq1 := sq_nonneg ((f - e) - (g - f) / 2)
  have e1 : (g - e) ^ 2 = (f - e) ^ 2 + 2 * ((f - e) * (g - f)) + (g - f) ^ 2 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    nlinarith [pow_pos x 2, pow_pos y 2, pow_pos l 2, pow_pos m 2, pow_pos r 2]

/-- The squared centered heights, as parts of the energies. -/
theorem centered :
    (a - (a + b + c) / 3) ^ 2 ≤ 2/3 * energyT a b c ∧
    (b - (a + b + c) / 3) ^ 2 ≤ 1/6 * energyT a b c ∧
    (d - (d + e + f + g) / 4) ^ 2 ≤ 3/4 * energyB d e f g ∧
    (g - (d + e + f + g) / 4) ^ 2 ≤ 3/4 * energyB d e f g ∧
    (e - (d + e + f + g) / 4) ^ 2 ≤ 1/4 * energyB d e f g ∧
    (f - (d + e + f + g) / 4) ^ 2 ≤ 1/4 * energyB d e f g := by
  obtain ⟨x, y, l, m, r⟩ := h.gaps_pos
  have xy := mul_pos x y
  have ml := mul_pos m l
  have mr := mul_pos m r
  have lr := mul_pos l r
  rw [energyT_gaps, energyB_gaps]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (c - b), sq_nonneg (e - d), sq_nonneg (f - e), sq_nonneg (g - f),
      sq_nonneg ((e - d) + (g - f))]

/-- Any two labels of different groups. -/
theorem mixed {u v α β : ℝ} (ha : 0 < α) (hb : 0 < β)
    (hu : (u - (a + b + c) / 3) ^ 2 ≤ α * energyT a b c)
    (hv : (v - (d + e + f + g) / 4) ^ 2 ≤ β * energyB d e f g) :
    (u - v) ^ 2 ≤ (α + β + 2/147) * 2 := by
  have k := mixed_le (p := u - (a + b + c) / 3) (q := -(v - (d + e + f + g) / 4))
    (D := -((d + e + f + g) / 4 - (a + b + c) / 3)) (t := 2) ha hb hu (by rwa [neg_sq])
    (by rw [neg_sq]; exact h.energy.le)
  convert k using 1
  ring

/-- A middle label and one of the other group. The constant is 4/3 (L - 3/4). -/
theorem middle_mixed : (a - e) ^ 2 ≤ 547/294 ∧ (a - f) ^ 2 ≤ 547/294 ∧ (b - d) ^ 2 ≤ 547/294 ∧
    (b - e) ^ 2 ≤ 547/294 := by
  obtain ⟨ha, hb, hd, -, he, hf⟩ := h.centered
  refine ⟨(h.mixed ?_ ?_ ha he).trans ?_, (h.mixed ?_ ?_ ha hf).trans ?_,
    (h.mixed ?_ ?_ hb hd).trans ?_, (h.mixed ?_ ?_ hb he).trans ?_⟩ <;> norm_num

/-- All heights are in an interval of length 2. -/
theorem range : (a - c) ^ 2 ≤ 4 ∧ (d - g) ^ 2 ≤ 4 ∧ (a - d) ^ 2 ≤ 4 ∧ (a - g) ^ 2 ≤ 4 := by
  obtain ⟨ha, -, hd, hg, -, -⟩ := h.centered
  obtain ⟨x, y, l, m, r⟩ := h.gaps_pos
  refine ⟨?_, ?_, (h.mixed ?_ ?_ ha hd).trans ?_, (h.mixed ?_ ?_ ha hg).trans ?_⟩ <;>
    try norm_num
  all_goals
    have en := h.energy
    rw [energyT_gaps, energyB_gaps] at en
    have D := sq_nonneg ((d + e + f + g) / 4 - (a + b + c) / 3)
    nlinarith [mul_pos x y, mul_pos m l, mul_pos m r, mul_pos l r, sq_nonneg ((b - a) - (c - b)),
      sq_nonneg ((e - d) - (g - f)), sq_nonneg (f - e), sq_nonneg (e - d), sq_nonneg (g - f)]

/-- The lowest labels of both groups, if their upper neighbors are the only ones
that they are close to. -/
theorem lowest_lowest (y : 1 ≤ c - b) (r : 1 ≤ g - f) : (a - d) ^ 2 ≤ 547/294 := by
  obtain ⟨x, y0, l, m, r0⟩ := h.gaps_pos
  have ha : (a - (a + b + c) / 3) ^ 2 ≤ 2/3 * (energyT a b c - 1/2) := by
    rw [energyT_gaps]
    nlinarith
  have hd : (d - (d + e + f + g) / 4) ^ 2 ≤ 3/4 * (energyB d e f g - 1/2) := by
    rw [energyB_gaps]
    nlinarith [mul_pos m l, mul_pos m r0, mul_pos l r0, sq_nonneg (f - e)]
  have k := mixed_le (α := 2/3) (β := 3/4) (p := a - (a + b + c) / 3)
    (q := -(d - (d + e + f + g) / 4)) (D := -((d + e + f + g) / 4 - (a + b + c) / 3)) (t := 1)
    (by norm_num) (by norm_num) ha (by rwa [neg_sq]) (by rw [neg_sq]; linarith [h.energy])
  refine le_trans (le_of_eq ?_) (k.trans (by norm_num))
  ring

/-- The lowest label of the triangle and the highest of the tetrahedron. -/
theorem lowest_highest (y : 1 ≤ c - b) (l : 1 ≤ e - d) : (a - g) ^ 2 ≤ 547/294 := by
  obtain ⟨x, y0, l0, m, r⟩ := h.gaps_pos
  have ha : (a - (a + b + c) / 3) ^ 2 ≤ 2/3 * (energyT a b c - 1/2) := by
    rw [energyT_gaps]
    nlinarith
  have hg : (g - (d + e + f + g) / 4) ^ 2 ≤ 3/4 * (energyB d e f g - 1/2) := by
    rw [energyB_gaps]
    nlinarith [mul_pos m l0, mul_pos m r, mul_pos l0 r, sq_nonneg (f - e)]
  have k := mixed_le (α := 2/3) (β := 3/4) (p := a - (a + b + c) / 3)
    (q := -(g - (d + e + f + g) / 4)) (D := -((d + e + f + g) / 4 - (a + b + c) / 3)) (t := 1)
    (by norm_num) (by norm_num) ha (by rwa [neg_sq]) (by rw [neg_sq]; linarith [h.energy])
  refine le_trans (le_of_eq ?_) (k.trans (by norm_num))
  ring

/-- If `ab` and `ef` are both long gaps, then little energy is left for the other terms. -/
theorem lt_of_double_gap (x : 1 ≤ b - a) (m : 1 ≤ f - e) : e < b := by
  obtain ⟨x0, y, l, m0, r⟩ := h.gaps_pos
  have en := h.energy
  rw [energyT_gaps, energyB_gaps] at en
  set D := (d + e + f + g) / 4 - (a + b + c) / 3 with hD
  have small : 4/3 * (b - a - 1) + 2/3 * (c - b) + (e - d) + (g - f) + 147/2 * D ^ 2 ≤ 1/3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr x) y.le, mul_nonneg (sub_nonneg.mpr m) l.le,
      mul_nonneg (sub_nonneg.mpr m) r.le, mul_pos l r, sq_nonneg (b - a - 1), pow_pos y 2,
      pow_pos l 2, pow_pos r 2]
  have D1 : D ≤ 1/12 := by
    by_contra! w
    nlinarith
  linarith [sq_nonneg D]

end Heights

end TriTet6
