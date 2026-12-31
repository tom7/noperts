module

public import Mathlib

@[expose] public section

/-!
# The two-ray test for an interior lift at a crossing (Task 33)

Formalizes the exact elimination theorem from `7f/review13/REPORT.md`:

For a motion `y` at a crossing with one collapsed edge parameterized by
`t ∈ [0, 1]`, write the two changing contact slacks (one increasing, one
decreasing) as:
```
F(y, t) = c(y) - (1 - t) * a(y),      G(y, t) = d(y) - t * b(y),
```
with linear forms `a, b, c, d : E →ₗ[ℝ] ℝ`, and define the quadratic
```
Q(y) = b(y) * c(y) + a(y) * d(y) - a(y) * b(y).
```

1. `exists_interior_lift_iff_Q_pos`: For `a, b, c, d > 0`, there exists
   `t ∈ (0, 1)` with `F(t) > 0` and `G(t) > 0` if and only if `0 < Q`.
2. `interior_lift_requires_opposite_slopes`: If neither endpoint `t = 0` nor
   `t = 1` makes both affine slacks strictly positive, then any interior
   `t ∈ (0, 1)` making both strictly positive forces the two slopes to have
   strictly opposite signs.
3. `two_ray_pair_bound`: Given a finite generating set `g : ι → E` of a weak
   cone on which `a, b, c, d ≥ 0` and a strictly feasible point `y_int`, there
   exists a strictly feasible point with `0 < Q` if and only if some single
   generator or nonnegative pair `g i + s • g j` (`s ≥ 0`) satisfies `0 < Q`.
-/

namespace MinimalityExtra.TwoRayTest

/-- The quadratic `Q(a, b, c, d) = b*c + a*d - a*b`. -/
def Qval (a b c d : ℝ) : ℝ := b * c + a * d - a * b

/-- **1D lift elimination (Task 33, part 1):**
For `a, b, c, d > 0`, the open interval `max 0 (1 - c/a) < t < min 1 (d/b)`
is nonempty if and only if `0 < b * c + a * d - a * b`. -/
theorem exists_interior_lift_iff_Q_pos {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (∃ t : ℝ, 0 < t ∧ t < 1 ∧ 0 < c - (1 - t) * a ∧ 0 < d - t * b) ↔
      0 < Qval a b c d := by
  unfold Qval
  constructor
  · rintro ⟨t, ht0, ht1, hF, hG⟩
    have h1 : 1 - c / a < t := by
      have : a - c < t * a := by linarith
      have : (a - c) / a < t := (div_lt_iff₀ ha).mpr this
      have he : (a - c) / a = 1 - c / a := by field_simp [ha.ne']
      linarith
    have h2 : t < d / b := (lt_div_iff₀ hb).mpr (by linarith)
    have h12 : 1 - c / a < d / b := h1.trans h2
    have hmul := mul_lt_mul_of_pos_left h12 (mul_pos ha hb)
    have heL : a * b * (1 - c / a) = a * b - b * c := by field_simp [ha.ne']
    have heR : a * b * (d / b) = a * d := by field_simp [hb.ne']
    rw [heL, heR] at hmul
    linarith
  · intro hQ
    set lo := max (0 : ℝ) (1 - c / a)
    set hi := min (1 : ℝ) (d / b)
    have hlt : lo < hi := by
      refine max_lt (lt_min one_pos (div_pos hd hb)) (lt_min ?_ ?_)
      · have : 0 < c / a := div_pos hc ha
        linarith
      · have hmul : a * b * (1 - c / a) < a * b * (d / b) := by
          have heL : a * b * (1 - c / a) = a * b - b * c := by field_simp [ha.ne']
          have heR : a * b * (d / b) = a * d := by field_simp [hb.ne']
          rw [heL, heR]; linarith
        exact lt_of_mul_lt_mul_left hmul (mul_pos ha hb).le
    set t := (lo + hi) / 2 with ht_def
    have hlo_t : lo < t := by linarith
    have ht_hi : t < hi := by linarith
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) hlo_t
    have ht1 : t < 1 := lt_of_lt_of_le ht_hi (min_le_left _ _)
    have hF_t : 1 - c / a < t := lt_of_le_of_lt (le_max_right _ _) hlo_t
    have hG_t : t < d / b := lt_of_lt_of_le ht_hi (min_le_right _ _)
    have hF : 0 < c - (1 - t) * a := by
      have : a - c < t * a := by
        have := mul_lt_mul_of_pos_left hF_t ha
        have he : a * (1 - c / a) = a - c := by field_simp [ha.ne']
        rw [he] at this; linarith
      linarith
    have hG : 0 < d - t * b := by
      have := (lt_div_iff₀ hb).mp hG_t
      linarith
    exact ⟨t, ht0, ht1, hF, hG⟩

/-- **Opposite slopes required when both endpoints fail (Task 33, part 1):**
For two affine slacks `f₀ + s₁ * t` and `g₀ + s₂ * t` on `[0, 1]`, if neither
`t = 0` nor `t = 1` makes both strictly positive, then any interior
`t ∈ (0, 1)` making both strictly positive forces `s₁ * s₂ < 0`. -/
theorem interior_lift_requires_opposite_slopes {f₀ g₀ s₁ s₂ t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (hfail0 : ¬ (0 < f₀ ∧ 0 < g₀))
    (hfail1 : ¬ (0 < f₀ + s₁ ∧ 0 < g₀ + s₂))
    (hf : 0 < f₀ + s₁ * t) (hg : 0 < g₀ + s₂ * t) :
    s₁ * s₂ < 0 := by
  have hs1_or : 0 < s₁ ∨ 0 < s₂ := by
    by_contra h; push Not at h
    have hf0 : 0 < f₀ := by nlinarith
    have hg0 : 0 < g₀ := by nlinarith
    exact hfail0 ⟨hf0, hg0⟩
  have hs2_or : s₁ < 0 ∨ s₂ < 0 := by
    by_contra h; push Not at h
    have hf1 : 0 < f₀ + s₁ := by nlinarith
    have hg1 : 0 < g₀ + s₂ := by nlinarith
    exact hfail1 ⟨hf1, hg1⟩
  rcases hs1_or with h1p | h2p
  · rcases hs2_or with h1n | h2n
    · linarith
    · exact mul_neg_of_pos_of_neg h1p h2n
  · rcases hs2_or with h1n | h2n
    · exact mul_neg_of_neg_of_pos h1n h2p
    · linarith

/-- Helper: small positive perturbation of a nonnegative linear pair `(x, y)`
with `a(x) = b(x) = 0`, `c(x) > 0`, and `b(y) > 0` yields `Q(x + ε • y) > 0`. -/
private theorem pair_perturb_c {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b c d : E →ₗ[ℝ] ℝ) {x y : E}
    (hax : a x = 0) (hbx : b x = 0) (hcx : 0 < c x) (hdx : 0 ≤ d x)
    (hay : 0 ≤ a y) (hby : 0 < b y) (_hcy : 0 ≤ c y) (_hdy : 0 ≤ d y) :
    ∃ s : ℝ, 0 < s ∧
      0 < Qval (a (x + s • y)) (b (x + s • y)) (c (x + s • y)) (d (x + s • y)) := by
  have hQ_eq : ∀ s : ℝ,
      Qval (a (x + s • y)) (b (x + s • y)) (c (x + s • y)) (d (x + s • y)) =
        s * (b y * c x + a y * d x) + s ^ 2 * (b y * c y + a y * d y - a y * b y) := by
    intro s
    simp only [Qval, map_add, map_smul, smul_eq_mul, hax, hbx]
    ring
  set A := b y * c x + a y * d x
  have hA : 0 < A := by nlinarith
  set B := |b y * c y + a y * d y - a y * b y| + 1
  have hB : 0 < B := by positivity
  set s := A / (2 * B)
  have hs : 0 < s := div_pos hA (by linarith)
  refine ⟨s, hs, ?_⟩
  rw [hQ_eq s]
  have hle : -(B) ≤ b y * c y + a y * d y - a y * b y := by
    have := neg_abs_le (b y * c y + a y * d y - a y * b y)
    dsimp only [B]; linarith
  have hquad : s * A - s ^ 2 * B = s * A / 2 := by
    simp only [s]; field_simp [hB.ne']; ring
  nlinarith

/-- Symmetric helper when `d(x) > 0` and `a(y) > 0`. -/
private theorem pair_perturb_d {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b c d : E →ₗ[ℝ] ℝ) {x y : E}
    (hax : a x = 0) (hbx : b x = 0) (hcx : 0 ≤ c x) (hdx : 0 < d x)
    (hay : 0 < a y) (hby : 0 ≤ b y) (_hcy : 0 ≤ c y) (_hdy : 0 ≤ d y) :
    ∃ s : ℝ, 0 < s ∧
      0 < Qval (a (x + s • y)) (b (x + s • y)) (c (x + s • y)) (d (x + s • y)) := by
  have hQ_eq : ∀ s : ℝ,
      Qval (a (x + s • y)) (b (x + s • y)) (c (x + s • y)) (d (x + s • y)) =
        s * (b y * c x + a y * d x) + s ^ 2 * (b y * c y + a y * d y - a y * b y) := by
    intro s
    simp only [Qval, map_add, map_smul, smul_eq_mul, hax, hbx]
    ring
  set A := b y * c x + a y * d x
  have hA : 0 < A := by nlinarith
  set B := |b y * c y + a y * d y - a y * b y| + 1
  have hB : 0 < B := by positivity
  set s := A / (2 * B)
  have hs : 0 < s := div_pos hA (by linarith)
  refine ⟨s, hs, ?_⟩
  rw [hQ_eq s]
  have hle : -(B) ≤ b y * c y + a y * d y - a y * b y := by
    have := neg_abs_le (b y * c y + a y * d y - a y * b y)
    dsimp only [B]; linarith
  have hquad : s * A - s ^ 2 * B = s * A / 2 := by
    simp only [s]; field_simp [hB.ne']; ring
  nlinarith

/-- **Two-ray pair bound (Task 33, part 2 — the main theorem):**
Given a finite family of cone generators `g : ι → E` on which `a, b, c, d ≥ 0`,
and a strictly feasible point `y_int` (for any additional family of linear
constraints `r`), there exists a strictly feasible nonnegative combination `Y`
with `0 < Q(Y)` if and only if some single generator `g i` or nonnegative pair
`g i + s • g j` (`s ≥ 0`) satisfies `0 < Q`. -/
theorem two_ray_pair_bound {E ι κ : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] [Fintype κ]
    (a b c d : E →ₗ[ℝ] ℝ) (r : κ → E →ₗ[ℝ] ℝ)
    (g : ι → E)
    (hg_a : ∀ i, 0 ≤ a (g i)) (hg_b : ∀ i, 0 ≤ b (g i))
    (hg_c : ∀ i, 0 ≤ c (g i)) (hg_d : ∀ i, 0 ≤ d (g i))
    (hg_r : ∀ i k, 0 ≤ r k (g i))
    (w_int : ι → ℝ) (hw_int : ∀ i, 0 ≤ w_int i)
    (hi_a : 0 < a (∑ i, w_int i • g i)) (hi_b : 0 < b (∑ i, w_int i • g i))
    (hi_c : 0 < c (∑ i, w_int i • g i)) (hi_d : 0 < d (∑ i, w_int i • g i))
    (hi_r : ∀ k, 0 < r k (∑ i, w_int i • g i)) :
    (∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
      let Y := ∑ i, w i • g i
      0 < a Y ∧ 0 < b Y ∧ 0 < c Y ∧ 0 < d Y ∧ (∀ k, 0 < r k Y) ∧
      0 < Qval (a Y) (b Y) (c Y) (d Y)) ↔
    (∃ i : ι, 0 < Qval (a (g i)) (b (g i)) (c (g i)) (d (g i))) ∨
    (∃ (i j : ι) (s : ℝ), 0 ≤ s ∧
      0 < Qval (a (g i + s • g j)) (b (g i + s • g j))
               (c (g i + s • g j)) (d (g i + s • g j))) := by
  classical
  constructor
  · rintro ⟨w, hw0, haY, hbY, hcY, hdY, _, hQY⟩
    set Y := ∑ i, w i • g i
    set k := a Y / b Y
    have hk_pos : 0 < k := div_pos haY hbY
    let h : ι → ℝ := fun i => w i * (a (g i) - k * b (g i))
    let L : ι → ℝ := fun i => w i * (c (g i) + k * d (g i) - k * b (g i))
    have hsum_h : ∑ i, h i = 0 := by
      calc ∑ i, h i
          = (∑ i, w i * a (g i)) - k * (∑ i, w i * b (g i)) := by
            simp only [h, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun i _ => by ring
        _ = a Y - k * b Y := by
            simp [Y, map_sum, map_smul, smul_eq_mul]
        _ = 0 := by
            simp only [k]; field_simp [hbY.ne']; ring
    have hsum_L : 0 < ∑ i, L i := by
      have hLY : ∑ i, L i = c Y + k * d Y - k * b Y := by
        calc ∑ i, L i
            = (∑ i, w i * c (g i)) + k * (∑ i, w i * d (g i)) -
              k * (∑ i, w i * b (g i)) := by
              simp only [L, mul_sub, mul_add, Finset.sum_sub_distrib,
                Finset.sum_add_distrib, Finset.mul_sum]
              congr 1
              · congr 1
                exact Finset.sum_congr rfl fun i _ => by ring
              · exact Finset.sum_congr rfl fun i _ => by ring
          _ = c Y + k * d Y - k * b Y := by
              simp [Y, map_sum, map_smul, smul_eq_mul]
      rw [hLY]
      have hQ_eq : Qval (a Y) (b Y) (c Y) (d Y) = b Y * (c Y + k * d Y - k * b Y) := by
        unfold Qval; simp only [k]; field_simp [hbY.ne']
      rw [hQ_eq] at hQY
      exact pos_of_mul_pos_right hQY hbY.le
    -- Check if some `h i = 0` term already has `L i > 0`.
    by_cases hzero : ∃ i : ι, h i = 0 ∧ 0 < L i
    · obtain ⟨i, hi_h, hi_L⟩ := hzero
      have hwi_pos : 0 < w i := by
        by_contra h0; push Not at h0
        have : w i = 0 := le_antisymm h0 (hw0 i)
        simp [L, this] at hi_L
      have hg_h : a (g i) = k * b (g i) := by
        have := (mul_eq_zero.mp hi_h).resolve_left hwi_pos.ne'
        linarith
      have hg_L : 0 < c (g i) + k * d (g i) - k * b (g i) :=
        pos_of_mul_pos_right hi_L hwi_pos.le
      by_cases hbi : 0 < b (g i)
      · refine Or.inl ⟨i, ?_⟩
        unfold Qval; rw [hg_h]
        nlinarith
      · have hbi0 : b (g i) = 0 := le_antisymm (not_lt.mp hbi) (hg_b i)
        have hai0 : a (g i) = 0 := by rw [hg_h, hbi0, mul_zero]
        have hcd : 0 < c (g i) + k * d (g i) := by linarith
        by_cases hci : 0 < c (g i)
        · have hex_b : ∃ j : ι, 0 < b (g j) := by
            by_contra hall; push Not at hall
            have : b Y ≤ 0 := by
              rw [show b Y = ∑ j, w j * b (g j) by simp [Y, map_sum, map_smul, smul_eq_mul]]
              exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw0 j) (hall j)
            linarith
          obtain ⟨j, hbj⟩ := hex_b
          obtain ⟨s, hs, hQ⟩ := pair_perturb_c a b c d hai0 hbi0 hci (hg_d i)
            (hg_a j) hbj (hg_c j) (hg_d j)
          exact Or.inr ⟨i, j, s, hs.le, hQ⟩
        · have hdi : 0 < d (g i) := by
            have hci0 : c (g i) = 0 := le_antisymm (not_lt.mp hci) (hg_c i)
            nlinarith
          have hex_a : ∃ j : ι, 0 < a (g j) := by
            by_contra hall; push Not at hall
            have : a Y ≤ 0 := by
              rw [show a Y = ∑ j, w j * a (g j) by simp [Y, map_sum, map_smul, smul_eq_mul]]
              exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw0 j) (hall j)
            linarith
          obtain ⟨j, haj⟩ := hex_a
          obtain ⟨s, hs, hQ⟩ := pair_perturb_d a b c d hai0 hbi0 (hg_c i) hdi
            haj (hg_b j) (hg_c j) (hg_d j)
          exact Or.inr ⟨i, j, s, hs.le, hQ⟩
    · -- All `h i = 0` terms have `L i ≤ 0`, so the nonzero `h` terms sum to > 0.
      push Not at hzero
      let Spos := Finset.univ.filter (fun i : ι => 0 < h i)
      let Sneg := Finset.univ.filter (fun i : ι => h i < 0)
      let Szer := Finset.univ.filter (fun i : ι => h i = 0)
      set P := ∑ i ∈ Spos, h i
      have hneg_sum : ∑ j ∈ Sneg, (-h j) = P := by
        have hpart : ∑ i, h i = (∑ i ∈ Spos, h i) + (∑ j ∈ Sneg, h j) + (∑ i ∈ Szer, h i) := by
          have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι => 0 < h i) h).symm
          have h2 : ∑ i ∈ Finset.univ.filter (fun i : ι => ¬ 0 < h i), h i =
              (∑ j ∈ Sneg, h j) + (∑ i ∈ Szer, h i) := by
            rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : ι => h i < 0) h]
            congr 1
            · refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext i; simp [Sneg]; intro hlt; exact hlt.le
            · refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext i; simp [Szer]; constructor
              · rintro ⟨h1, h2⟩; linarith
              · intro he; exact ⟨he.le, he.ge⟩
          linarith
        have hz : ∑ i ∈ Szer, h i = 0 :=
          Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
        have : ∑ j ∈ Sneg, (-h j) = -(∑ j ∈ Sneg, h j) := by
          simp [Finset.sum_neg_distrib]
        linarith
      have hL_nz : 0 < (∑ i ∈ Spos, L i) + (∑ j ∈ Sneg, L j) := by
        have hpart : ∑ i, L i = (∑ i ∈ Spos, L i) + (∑ j ∈ Sneg, L j) + (∑ i ∈ Szer, L i) := by
          have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι => 0 < h i) L).symm
          have h2 : ∑ i ∈ Finset.univ.filter (fun i : ι => ¬ 0 < h i), L i =
              (∑ j ∈ Sneg, L j) + (∑ i ∈ Szer, L i) := by
            rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : ι => h i < 0) L]
            congr 1
            · refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext i; simp [Sneg]; intro hlt; exact hlt.le
            · refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext i; simp [Szer]; constructor
              · rintro ⟨h1, h2⟩; linarith
              · intro he; exact ⟨he.le, he.ge⟩
          linarith
        have hz : ∑ i ∈ Szer, L i ≤ 0 :=
          Finset.sum_nonpos fun i hi => hzero i (Finset.mem_filter.mp hi).2
        linarith
      have hP_pos : 0 < P := by
        by_contra hnp; push Not at hnp
        have hSp : Spos = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi => ?_
          have hpos : 0 < h i := (Finset.mem_filter.mp hi).2
          have := Finset.single_le_sum (f := h) (fun x hx => (Finset.mem_filter.mp hx).2.le) hi
          linarith
        have hP0 : P = 0 := by simp [P, hSp]
        have hSn : Sneg = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun j hj => ?_
          have hpos : 0 < -h j := by linarith [(Finset.mem_filter.mp hj).2]
          have := Finset.single_le_sum (f := fun x => -h x)
            (fun x hx => by linarith [(Finset.mem_filter.mp hx).2]) hj
          linarith
        simp [hSp, hSn] at hL_nz
      -- Double sum of L((-h_j) y_i + h_i y_j) = P * (∑_{Spos} L + ∑_{Sneg} L) > 0.
      have hdbl : 0 < ∑ i ∈ Spos, ∑ j ∈ Sneg, ((-h j) * L i + h i * L j) := by
        have heq : ∑ i ∈ Spos, ∑ j ∈ Sneg, ((-h j) * L i + h i * L j) =
            P * ((∑ i ∈ Spos, L i) + (∑ j ∈ Sneg, L j)) := by
          have h1 : ∑ i ∈ Spos, ∑ j ∈ Sneg, (-h j) * L i = P * ∑ i ∈ Spos, L i := by
            calc ∑ i ∈ Spos, ∑ j ∈ Sneg, (-h j) * L i
                = ∑ i ∈ Spos, (∑ j ∈ Sneg, -h j) * L i :=
                  Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
              _ = ∑ i ∈ Spos, P * L i := by rw [hneg_sum]
              _ = P * ∑ i ∈ Spos, L i := (Finset.mul_sum _ _ _).symm
          have h2 : ∑ i ∈ Spos, ∑ j ∈ Sneg, h i * L j = P * ∑ j ∈ Sneg, L j := by
            rw [Finset.sum_comm]
            calc ∑ j ∈ Sneg, ∑ i ∈ Spos, h i * L j
                = ∑ j ∈ Sneg, P * L j :=
                  Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
              _ = P * ∑ j ∈ Sneg, L j := (Finset.mul_sum _ _ _).symm
          simp only [Finset.sum_add_distrib, h1, h2]; ring
        rw [heq]; exact mul_pos hP_pos hL_nz
      -- Pick a pair (i, j) ∈ Spos × Sneg with positive pair L value.
      have hex_pair : ∃ i ∈ Spos, ∃ j ∈ Sneg, 0 < (-h j) * L i + h i * L j := by
        by_contra hall; push Not at hall
        have : ∑ i ∈ Spos, ∑ j ∈ Sneg, ((-h j) * L i + h i * L j) ≤ 0 :=
          Finset.sum_nonpos fun i hi => Finset.sum_nonpos fun j hj => hall i hi j hj
        linarith
      obtain ⟨i, hi, j, hj, hLpair⟩ := hex_pair
      have hhi : 0 < h i := (Finset.mem_filter.mp hi).2
      have hhj : h j < 0 := (Finset.mem_filter.mp hj).2
      have hwi : 0 < w i := by
        by_contra h0; push Not at h0
        have : w i = 0 := le_antisymm h0 (hw0 i)
        simp [h, this] at hhi
      have hwj : 0 < w j := by
        by_contra h0; push Not at h0
        have : w j = 0 := le_antisymm h0 (hw0 j)
        simp [h, this] at hhj
      set s := (h i * w j) / ((-h j) * w i)
      have hs : 0 < s := div_pos (mul_pos hhi hwj) (mul_pos (by linarith) hwi)
      refine Or.inr ⟨i, j, s, hs.le, ?_⟩
      set z := g i + s • g j
      have hz_scale : ((-h j) * w i) • z = (-h j) • (w i • g i) + h i • (w j • g j) := by
        have e : ((-h j) * w i) * s = h i * w j := by
          simp only [s]; field_simp [hhj.ne, hwi.ne']
        simp only [z, smul_add, smul_smul, e]
      have hz_h : a z = k * b z := by
        have hsum_z : ((-h j) * w i) * (a z - k * b z) = (-h j) * h i + h i * h j := by
          have := congrArg (fun v => a v - k * b v) hz_scale
          simp only [map_add, map_smul, smul_eq_mul, h] at this ⊢
          linarith
        have h0 : ((-h j) * w i) * (a z - k * b z) = 0 := by linarith
        have := (mul_eq_zero.mp h0).resolve_left (mul_pos (by linarith : 0 < -h j) hwi).ne'
        linarith
      have hz_L : 0 < c z + k * d z - k * b z := by
        have hsum_z : ((-h j) * w i) * (c z + k * d z - k * b z) =
            (-h j) * L i + h i * L j := by
          have := congrArg (fun v => c v + k * d v - k * b v) hz_scale
          simp only [map_add, map_smul, smul_eq_mul, L] at this ⊢
          linarith
        have hpos : 0 < ((-h j) * w i) * (c z + k * d z - k * b z) := by linarith
        exact pos_of_mul_pos_right hpos (mul_pos (by linarith : 0 < -h j) hwi).le
      have hbj_pos : 0 < b (g j) := by
        have hga : a (g j) - k * b (g j) < 0 := by
          have : w j * (a (g j) - k * b (g j)) < 0 := hhj
          nlinarith
        nlinarith [hg_a j]
      have hz_b : 0 < b z := by
        simp only [z, map_add, map_smul, smul_eq_mul]
        nlinarith [hg_b i]
      unfold Qval; rw [hz_h]
      nlinarith
  · intro hpair
    have hpert : ∀ (w₀ : ι → ℝ), (∀ i, 0 ≤ w₀ i) →
        0 < Qval (a (∑ i, w₀ i • g i)) (b (∑ i, w₀ i • g i))
                 (c (∑ i, w₀ i • g i)) (d (∑ i, w₀ i • g i)) →
        ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
          let Y := ∑ i, w i • g i
          0 < a Y ∧ 0 < b Y ∧ 0 < c Y ∧ 0 < d Y ∧ (∀ k, 0 < r k Y) ∧
          0 < Qval (a Y) (b Y) (c Y) (d Y) := by
      intro w₀ hw₀ hQ₀
      set x := ∑ i, w₀ i • g i
      set y_int := ∑ i, w_int i • g i
      have hax : 0 ≤ a x := by
        rw [show a x = ∑ i, w₀ i * a (g i) by simp [x, map_sum, map_smul, smul_eq_mul]]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (hg_a i)
      have hbx : 0 ≤ b x := by
        rw [show b x = ∑ i, w₀ i * b (g i) by simp [x, map_sum, map_smul, smul_eq_mul]]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (hg_b i)
      have hcx : 0 ≤ c x := by
        rw [show c x = ∑ i, w₀ i * c (g i) by simp [x, map_sum, map_smul, smul_eq_mul]]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (hg_c i)
      have hdx : 0 ≤ d x := by
        rw [show d x = ∑ i, w₀ i * d (g i) by simp [x, map_sum, map_smul, smul_eq_mul]]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (hg_d i)
      have hrx : ∀ k, 0 ≤ r k x := fun k => by
        rw [show r k x = ∑ i, w₀ i * r k (g i) by simp [x, map_sum, map_smul, smul_eq_mul]]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (hg_r i k)
      let f : ℝ → ℝ := fun ε =>
        Qval (a x + ε * a y_int) (b x + ε * b y_int)
             (c x + ε * c y_int) (d x + ε * d y_int)
      have hf_cont : Continuous f := by unfold f Qval; fun_prop
      have hf0 : 0 < f 0 := by simpa [f] using hQ₀
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
        ((isOpen_lt continuous_const hf_cont).mem_nhds hf0)
      set ε := δ / 2 with hε_def
      have hε : 0 < ε := by linarith
      refine ⟨fun i => w₀ i + ε * w_int i, fun i => by nlinarith [hw₀ i, hw_int i], ?_⟩
      have hY : ∑ i, (w₀ i + ε * w_int i) • g i = x + ε • y_int := by
        simp only [x, y_int, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      dsimp only
      rw [hY]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [map_add, map_smul, smul_eq_mul]; nlinarith
      · simp only [map_add, map_smul, smul_eq_mul]; nlinarith
      · simp only [map_add, map_smul, smul_eq_mul]; nlinarith
      · simp only [map_add, map_smul, smul_eq_mul]; nlinarith
      · intro k; simp only [map_add, map_smul, smul_eq_mul]; nlinarith [hrx k, hi_r k]
      · simp only [map_add, map_smul, smul_eq_mul]
        exact hball (by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
          linarith)
    rcases hpair with ⟨i, hi⟩ | ⟨i, j, s, hs, hij⟩
    · refine hpert (fun m => if m = i then 1 else 0) (fun m => by split_ifs <;> norm_num) ?_
      simpa using hi
    · refine hpert (fun m => (if m = i then 1 else 0) + (if m = j then s else 0))
        (fun m => by split_ifs <;> linarith) ?_
      have he : ∑ m, ((if m = i then (1 : ℝ) else 0) + (if m = j then s else 0)) • g m =
          g i + s • g j := by
        simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [he]; exact hij

/-- **Converse of the two-ray pair bound:**
If `x` lies in the weak cone (`a, b, c, d, r ≥ 0`) with `0 < Q(x)`, and `y_int`
is any strictly feasible point (`a, b, c, d, r > 0`), then for sufficiently
small `ε > 0`, `x + ε • y_int` satisfies all strict linear inequalities AND
`0 < Q(x + ε • y_int)`. -/
theorem two_ray_converse {E κ : Type*} [AddCommGroup E] [Module ℝ E]
    (a b c d : E →ₗ[ℝ] ℝ) (r : κ → E →ₗ[ℝ] ℝ)
    {x y_int : E}
    (hax : 0 ≤ a x) (hbx : 0 ≤ b x) (hcx : 0 ≤ c x) (hdx : 0 ≤ d x)
    (hrx : ∀ k, 0 ≤ r k x)
    (hQx : 0 < Qval (a x) (b x) (c x) (d x))
    (hai : 0 < a y_int) (hbi : 0 < b y_int)
    (hci : 0 < c y_int) (hdi : 0 < d y_int)
    (hri : ∀ k, 0 < r k y_int) :
    ∃ ε : ℝ, 0 < ε ∧
      0 < a (x + ε • y_int) ∧ 0 < b (x + ε • y_int) ∧
      0 < c (x + ε • y_int) ∧ 0 < d (x + ε • y_int) ∧
      (∀ k, 0 < r k (x + ε • y_int)) ∧
      0 < Qval (a (x + ε • y_int)) (b (x + ε • y_int))
               (c (x + ε • y_int)) (d (x + ε • y_int)) := by
  let f : ℝ → ℝ := fun ε =>
    Qval (a x + ε * a y_int) (b x + ε * b y_int) (c x + ε * c y_int) (d x + ε * d y_int)
  have hf_cont : Continuous f := by
    unfold f Qval; fun_prop
  have hf0 : 0 < f 0 := by
    simpa [f] using hQx
  have hmem : {ε : ℝ | 0 < f ε} ∈ nhds (0 : ℝ) :=
    (isOpen_lt continuous_const hf_cont).mem_nhds hf0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨δ / 2, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [map_add, map_smul, smul_eq_mul]; nlinarith
  · simp only [map_add, map_smul, smul_eq_mul]; nlinarith
  · simp only [map_add, map_smul, smul_eq_mul]; nlinarith
  · simp only [map_add, map_smul, smul_eq_mul]; nlinarith
  · intro k; simp only [map_add, map_smul, smul_eq_mul]; nlinarith [hrx k, hri k]
  · simp only [map_add, map_smul, smul_eq_mul]
    exact hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < δ / 2)]
      linarith)

/-- **Soundness contrapositive for negative two-ray certificates (Task 33):**
If every single generator `g i` and every nonnegative pair `g i + s • g j`
(`s ≥ 0`) satisfies `Q ≤ 0`, then NO strictly feasible nonnegative combination
of the generators satisfies `0 < Q`. -/
theorem two_ray_certified_closed {E ι κ : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] [Fintype κ]
    (a b c d : E →ₗ[ℝ] ℝ) (r : κ → E →ₗ[ℝ] ℝ)
    (g : ι → E)
    (hg_a : ∀ i, 0 ≤ a (g i)) (hg_b : ∀ i, 0 ≤ b (g i))
    (hg_c : ∀ i, 0 ≤ c (g i)) (hg_d : ∀ i, 0 ≤ d (g i))
    (hg_r : ∀ i k, 0 ≤ r k (g i))
    (w_int : ι → ℝ) (hw_int : ∀ i, 0 ≤ w_int i)
    (hi_a : 0 < a (∑ i, w_int i • g i)) (hi_b : 0 < b (∑ i, w_int i • g i))
    (hi_c : 0 < c (∑ i, w_int i • g i)) (hi_d : 0 < d (∑ i, w_int i • g i))
    (hi_r : ∀ k, 0 < r k (∑ i, w_int i • g i))
    (hsingle : ∀ i : ι, Qval (a (g i)) (b (g i)) (c (g i)) (d (g i)) ≤ 0)
    (hpair : ∀ (i j : ι) (s : ℝ), 0 ≤ s →
      Qval (a (g i + s • g j)) (b (g i + s • g j))
           (c (g i + s • g j)) (d (g i + s • g j)) ≤ 0) :
    ¬ ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
      let Y := ∑ i, w i • g i
      0 < a Y ∧ 0 < b Y ∧ 0 < c Y ∧ 0 < d Y ∧ (∀ k, 0 < r k Y) ∧
      0 < Qval (a Y) (b Y) (c Y) (d Y) := by
  intro hex
  rcases (two_ray_pair_bound a b c d r g hg_a hg_b hg_c hg_d hg_r
    w_int hw_int hi_a hi_b hi_c hi_d hi_r).mp hex with
    ⟨i, hi⟩ | ⟨i, j, s, hs, hij⟩
  · linarith [hsingle i]
  · linarith [hpair i j s hs]

end MinimalityExtra.TwoRayTest
