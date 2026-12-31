module

public import MinimalityExtra.FreeCorners

@[expose] public section

/-!
# Soundness of search filters for seven-face polytopes (Task 15)

Formalizes the exact algebraic arguments from `7f/filters/README.md`:

1. **Crossing chain-lift rules (§1):**
   - `vel_shift_by_view`: shifting a lift `x` by `t • u` shifts `⟪m, cross ω x + τ⟫`
     by `t * ⟪m, cross ω u⟫`.
   - `chord_strict_inward`: strict inward velocity at both endpoints of a chord
     implies strict inward velocity on the entire segment.
   - `upper_chain_of_D_nonneg` / `lower_chain_of_D_nonpos`: sign of `D = ⟪m, cross ω u⟫`
     determines whether the upper chain (`t ≥ 0`) or lower chain (`t ≤ 0`) passes.
   - `crossing_sign_trichotomy_upper` / `crossing_sign_trichotomy_lower`: the exact
     case splits for unique, lower, and higher lifts at a crossing of faces `F, G`.

2. **Polynomial balance certificate soundness (§3):**
   - `poly_balance_sound`: for any `d : ℕ` and matrices `A, B : Fin m → Fin n → ℝ`,
     if nonnegative vectors `p : Fin (d + 1) → Fin m → ℝ` have strictly positive
     total sum and satisfy the homogeneous coefficient-matching equations
     `Aᵀ p₀ = 0`, `Aᵀ p_j + Bᵀ p_{j-1} = 0` (`1 ≤ j ≤ d`), `Bᵀ p_d = 0`,
     then for every `s, t > 0` no motion `x : Fin n → ℝ` makes every row of
     `s A x + t B x` strictly positive.
-/

open scoped RealInnerProductSpace
open Finset Minimality

namespace MinimalityExtra.SearchFilters

/-! ### 1. Chain-lift velocity linearity and crossing continuation signs -/

/-- Shifting a lift `x` along the view direction `u` by `t • u` shifts the inward
velocity `⟪m, cross ω x + τ⟫` by `t * ⟪m, cross ω u⟫`. -/
theorem vel_shift_by_view (m ω τ x u : ℝ³) (t : ℝ) :
    ⟪m, cross ω (x + t • u) + τ⟫ = ⟪m, cross ω x + τ⟫ + t * ⟪m, cross ω u⟫ := by
  have hcross : cross ω (x + t • u) = cross ω x + t • cross ω u := by
    ext i; fin_cases i <;> simp [cross] <;> ring
  rw [hcross]
  have hadd : cross ω x + t • cross ω u + τ = (cross ω x + τ) + t • cross ω u := by abel
  rw [hadd, inner_add_right, real_inner_smul_right]

/-- Strict inward velocity at both endpoints `x, y` of a chord implies strict
inward velocity at every convex combination `(1 - w) • x + w • y` (`0 ≤ w ≤ 1`). -/
theorem chord_strict_inward {m ω τ x y : ℝ³} {w : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hx : 0 < ⟪m, cross ω x + τ⟫) (hy : 0 < ⟪m, cross ω y + τ⟫) :
    0 < ⟪m, cross ω ((1 - w) • x + w • y) + τ⟫ := by
  have hcross : cross ω ((1 - w) • x + w • y) = (1 - w) • cross ω x + w • cross ω y := by
    ext i; fin_cases i <;> simp [cross] <;> ring
  have hadd : (1 - w) • cross ω x + w • cross ω y + τ =
      (1 - w) • (cross ω x + τ) + w • (cross ω y + τ) := by module
  rw [hcross, hadd, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rcases eq_or_lt_of_le hw0 with rfl | hw0'
  · simpa using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hx.le) (mul_pos hw0' hy)

/-- If `D = ⟪m, cross ω u⟫ ≥ 0`, every lift with `t ≥ 0` (the upper chain)
inherits strict positivity from the base point `x`. -/
theorem upper_chain_of_D_nonneg {m ω τ x u : ℝ³} {t : ℝ}
    (hx : 0 < ⟪m, cross ω x + τ⟫) (hD : 0 ≤ ⟪m, cross ω u⟫) (ht : 0 ≤ t) :
    0 < ⟪m, cross ω (x + t • u) + τ⟫ := by
  rw [vel_shift_by_view]
  nlinarith

/-- If `D = ⟪m, cross ω u⟫ ≤ 0`, every lift with `t ≤ 0` (the lower chain)
inherits strict positivity from the base point `x`. -/
theorem lower_chain_of_D_nonpos {m ω τ x u : ℝ³} {t : ℝ}
    (hx : 0 < ⟪m, cross ω x + τ⟫) (hD : ⟪m, cross ω u⟫ ≤ 0) (ht : t ≤ 0) :
    0 < ⟪m, cross ω (x + t • u) + τ⟫ := by
  rw [vel_shift_by_view]
  nlinarith

/-- Sign trichotomy for unique or lower crossing lifts: either `D_F ≤ 0`, or
`D_G ≤ 0`, or both `D_F > 0` and `D_G > 0` (so both upper chains pass). -/
theorem crossing_sign_trichotomy_upper (DF DG : ℝ) :
    DF ≤ 0 ∨ DG ≤ 0 ∨ (0 < DF ∧ 0 < DG) := by
  by_cases h1 : DF ≤ 0
  · exact Or.inl h1
  · by_cases h2 : DG ≤ 0
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩)

/-- Sign trichotomy for higher crossing lifts: either `0 ≤ D_F`, or `0 ≤ D_G`,
or both `D_F < 0` and `D_G < 0` (so shifting to the lower endpoint improves both). -/
theorem crossing_sign_trichotomy_lower (DF DG : ℝ) :
    0 ≤ DF ∨ 0 ≤ DG ∨ (DF < 0 ∧ DG < 0) := by
  by_cases h1 : 0 ≤ DF
  · exact Or.inl h1
  · by_cases h2 : 0 ≤ DG
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩)

/-! ### 2. Polynomial balance certificate soundness (`filters/README.md` §3) -/

/-- **Soundness of polynomial pressure balances on an open arc `u = s a + t b`
(`s, t > 0`).**
If nonnegative vectors `p : Fin (d + 1) → Fin m → ℝ` have strictly positive
total sum and satisfy:
- `∑ i, p 0 i * A i k = 0` for all `k`,
- `∑ i, p j i * A i k + ∑ i, p (j - 1) i * B i k = 0` for all `1 ≤ j ≤ d`, `k`,
- `∑ i, p d i * B i k = 0` for all `k`,
then for every `s, t > 0` there is no `x : Fin n → ℝ` such that
`0 < ∑ k, (s * A i k + t * B i k) * x k` for all `i : Fin m`. -/
theorem poly_balance_sound {m n d : ℕ}
    (A B : Fin m → Fin n → ℝ)
    (p : Fin (d + 1) → Fin m → ℝ)
    (hp0 : ∀ j i, 0 ≤ p j i)
    (hpsum : 0 < ∑ j : Fin (d + 1), ∑ i : Fin m, p j i)
    (hA0 : ∀ k : Fin n, ∑ i : Fin m, p ⟨0, Nat.zero_lt_succ d⟩ i * A i k = 0)
    (hmid : ∀ j : Fin d, ∀ k : Fin n,
      ∑ i : Fin m, p ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ i * A i k +
      ∑ i : Fin m, p ⟨j.1, Nat.lt_succ_of_lt j.2⟩ i * B i k = 0)
    (hBd : ∀ k : Fin n, ∑ i : Fin m, p ⟨d, Nat.lt_succ_self d⟩ i * B i k = 0)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ¬ ∃ x : Fin n → ℝ, ∀ i : Fin m, 0 < ∑ k : Fin n, (s * A i k + t * B i k) * x k := by
  rintro ⟨x, hx⟩
  -- Define the evaluated pressure vector `q i = ∑ j, s^(d - j) * t^j * p j i`.
  let q : Fin m → ℝ := fun i =>
    ∑ j : Fin (d + 1), s ^ (d - j.1) * t ^ j.1 * p j i
  have hq0 : ∀ i, 0 ≤ q i := fun i =>
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (pow_nonneg hs.le _) (pow_nonneg ht.le _)) (hp0 j i)
  have hq_pos : ∃ i, 0 < q i := by
    by_contra hall
    push Not at hall
    have hq_zero : ∀ i, q i = 0 := fun i => le_antisymm (hall i) (hq0 i)
    have hsum_zero : ∑ j : Fin (d + 1), ∑ i : Fin m, p j i = 0 := by
      have : ∀ j : Fin (d + 1), ∀ i : Fin m, p j i = 0 := fun j i => by
        have hqi := hq_zero i
        have hterm_le : s ^ (d - j.1) * t ^ j.1 * p j i ≤ q i :=
          Finset.single_le_sum (f := fun j' : Fin (d + 1) => s ^ (d - j'.1) * t ^ j'.1 * p j' i)
            (fun j' _ => mul_nonneg (mul_nonneg (pow_nonneg hs.le _) (pow_nonneg ht.le _))
              (hp0 j' i))
            (Finset.mem_univ j)
        have hcoef_pos : 0 < s ^ (d - j.1) * t ^ j.1 :=
          mul_pos (pow_pos hs _) (pow_pos ht _)
        have hle : p j i ≤ 0 := by nlinarith
        exact le_antisymm hle (hp0 j i)
      simp [this]
    linarith
  -- Show the weighted sum of columns vanishes for every `k : Fin n`.
  have hcol : ∀ k : Fin n, ∑ i : Fin m, q i * (s * A i k + t * B i k) = 0 := by
    intro k
    have hsplit : ∑ i : Fin m, q i * (s * A i k + t * B i k) =
        ∑ j : Fin (d + 1), s ^ (d + 1 - j.1) * t ^ j.1 * (∑ i : Fin m, p j i * A i k) +
        ∑ j : Fin (d + 1), s ^ (d - j.1) * t ^ (j.1 + 1) * (∑ i : Fin m, p j i * B i k) := by
      have h1 : ∑ i : Fin m, q i * (s * A i k) =
          ∑ j : Fin (d + 1), s ^ (d + 1 - j.1) * t ^ j.1 * (∑ i : Fin m, p j i * A i k) := by
        calc ∑ i : Fin m, (∑ j : Fin (d + 1), s ^ (d - j.1) * t ^ j.1 * p j i) * (s * A i k)
            = ∑ i : Fin m, ∑ j : Fin (d + 1),
                s ^ (d + 1 - j.1) * t ^ j.1 * (p j i * A i k) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              have he : d + 1 - j.1 = d - j.1 + 1 := by omega
              rw [he, pow_succ]; ring
          _ = ∑ j : Fin (d + 1), ∑ i : Fin m,
                s ^ (d + 1 - j.1) * t ^ j.1 * (p j i * A i k) := Finset.sum_comm
          _ = ∑ j : Fin (d + 1),
                s ^ (d + 1 - j.1) * t ^ j.1 * (∑ i : Fin m, p j i * A i k) :=
              Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      have h2 : ∑ i : Fin m, q i * (t * B i k) =
          ∑ j : Fin (d + 1), s ^ (d - j.1) * t ^ (j.1 + 1) * (∑ i : Fin m, p j i * B i k) := by
        calc ∑ i : Fin m, (∑ j : Fin (d + 1), s ^ (d - j.1) * t ^ j.1 * p j i) * (t * B i k)
            = ∑ i : Fin m, ∑ j : Fin (d + 1),
                s ^ (d - j.1) * t ^ (j.1 + 1) * (p j i * B i k) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [pow_succ]; ring
          _ = ∑ j : Fin (d + 1), ∑ i : Fin m,
                s ^ (d - j.1) * t ^ (j.1 + 1) * (p j i * B i k) := Finset.sum_comm
          _ = ∑ j : Fin (d + 1),
                s ^ (d - j.1) * t ^ (j.1 + 1) * (∑ i : Fin m, p j i * B i k) :=
              Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      have : ∑ i : Fin m, q i * (s * A i k + t * B i k) =
          ∑ i : Fin m, q i * (s * A i k) + ∑ i : Fin m, q i * (t * B i k) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, h1, h2]
    rw [hsplit]
    rw [Fin.sum_univ_succ (n := d) (f := fun j =>
      s ^ (d + 1 - j.1) * t ^ j.1 * (∑ i : Fin m, p j i * A i k))]
    rw [Fin.sum_univ_castSucc (n := d) (f := fun j =>
      s ^ (d - j.1) * t ^ (j.1 + 1) * (∑ i : Fin m, p j i * B i k))]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
    have h0' : ∑ i : Fin m, p 0 i * A i k = 0 := hA0 k
    have hd' : ∑ i : Fin m, p (Fin.last d) i * B i k = 0 := hBd k
    rw [h0', hd', mul_zero, mul_zero, zero_add, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have he : d + 1 - (j.1 + 1) = d - j.1 := by omega
    rw [he]
    have hm : ∑ i : Fin m, p j.succ i * A i k + ∑ i : Fin m, p j.castSucc i * B i k = 0 := hmid j k
    linear_combination s ^ (d - j.1) * t ^ (j.1 + 1) * hm
  -- Evaluate the vanishing balance on `x` to contradict strict positivity.
  have hzero : ∑ i : Fin m, q i * (∑ k : Fin n, (s * A i k + t * B i k) * x k) = 0 := by
    calc ∑ i : Fin m, q i * (∑ k : Fin n, (s * A i k + t * B i k) * x k)
        = ∑ i : Fin m, ∑ k : Fin n, q i * (s * A i k + t * B i k) * x k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin n, ∑ i : Fin m, q i * (s * A i k + t * B i k) * x k := Finset.sum_comm
      _ = ∑ k : Fin n, (∑ i : Fin m, q i * (s * A i k + t * B i k)) * x k :=
          Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
      _ = 0 := by simp [hcol]
  obtain ⟨i0, hi0⟩ := hq_pos
  have hpos : 0 < ∑ i : Fin m, q i * (∑ k : Fin n, (s * A i k + t * B i k) * x k) :=
    lt_of_lt_of_le (mul_pos hi0 (hx i0))
      (Finset.single_le_sum (fun i _ => mul_nonneg (hq0 i) (hx i).le) (Finset.mem_univ i0))
  linarith

/-- **3D open-arc closure from a polynomial pressure balance (Task 15, step 1):**
Given two endpoint views `a, b : ℝ³`, fixed edge vectors `e i` and lifts
`x i`, define the 6-column endpoint contact matrices
`A i k = ⟪cross a (e i), ...⟫` and `B i k = ⟪cross b (e i), ...⟫`
on `m = (ω, τ) : Fin 6 → ℝ`.
If `A` and `B` admit a degree-`d` nonnegative nonzero polynomial balance `p`,
then for every `s, t > 0` NO rigid motion `(ω, τ) : ℝ³ × ℝ³` makes every
contact `⟪cross (s • a + t • b) (e i), cross ω (x i) + τ⟫` strictly positive
on the open arc. -/
theorem poly_balance_blocks_arc {m d : ℕ}
    (a b : ℝ³) (e x : Fin m → ℝ³)
    (p : Fin (d + 1) → Fin m → ℝ)
    (hp0 : ∀ j i, 0 ≤ p j i)
    (hpsum : 0 < ∑ j : Fin (d + 1), ∑ i : Fin m, p j i)
    (row : ℝ³ → Fin m → Fin 6 → ℝ)
    (hrow_eq : ∀ (u : ℝ³) (i : Fin m) (ω τ : ℝ³),
      ⟪cross u (e i), cross ω (x i) + τ⟫ =
        ∑ k : Fin 6, row u i k * ![ω 0, ω 1, ω 2, τ 0, τ 1, τ 2] k)
    (hrow_lin : ∀ (s t : ℝ) (i : Fin m) (k : Fin 6),
      row (s • a + t • b) i k = s * row a i k + t * row b i k)
    (hA0 : ∀ k : Fin 6, ∑ i : Fin m, p ⟨0, Nat.zero_lt_succ d⟩ i * row a i k = 0)
    (hmid : ∀ j : Fin d, ∀ k : Fin 6,
      ∑ i : Fin m, p ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ i * row a i k +
      ∑ i : Fin m, p ⟨j.1, Nat.lt_succ_of_lt j.2⟩ i * row b i k = 0)
    (hBd : ∀ k : Fin 6, ∑ i : Fin m, p ⟨d, Nat.lt_succ_self d⟩ i * row b i k = 0)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ¬ ∃ ω τ : ℝ³, ∀ i : Fin m,
      0 < ⟪cross (s • a + t • b) (e i), cross ω (x i) + τ⟫ := by
  rintro ⟨ω, τ, hpos⟩
  refine poly_balance_sound (row a) (row b) p hp0 hpsum hA0 hmid hBd hs ht
    ⟨![ω 0, ω 1, ω 2, τ 0, τ 1, τ 2], fun i => ?_⟩
  have h := hpos i
  rw [hrow_eq (s • a + t • b) i ω τ] at h
  simpa only [hrow_lin s t i] using h

/-- **Hinge counting bound for open `2-4` arcs (Task 15, step 3):**
Given a finite set `A` of open `2-4` arcs and a finite set `H` of closed
hinges (`H.card ≤ 6`), if every arc `a ∈ A` is adjacent to at least one hinge
`h ∈ H` and each hinge `h ∈ H` is adjacent to at most `2` arcs in `A`, then
`A.card ≤ 12`. -/
theorem hinge_24_arc_bound {α η : Type*} [DecidableEq α] [DecidableEq η]
    (A : Finset α) (H : Finset η) (adj : α → η → Prop) [DecidableRel adj]
    (hH : H.card ≤ 6)
    (hcover : ∀ a ∈ A, ∃ h ∈ H, adj a h)
    (hdeg : ∀ h ∈ H, (A.filter (fun a => adj a h)).card ≤ 2) :
    A.card ≤ 12 := by
  have hsub : A ⊆ H.biUnion (fun h => A.filter (fun a => adj a h)) := by
    intro a ha
    obtain ⟨h, hh, hadj⟩ := hcover a ha
    exact Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_filter.mpr ⟨ha, hadj⟩⟩
  calc A.card
      ≤ (H.biUnion (fun h => A.filter (fun a => adj a h))).card := Finset.card_le_card hsub
    _ ≤ ∑ h ∈ H, (A.filter (fun a => adj a h)).card := Finset.card_biUnion_le
    _ ≤ ∑ _h ∈ H, 2 := Finset.sum_le_sum fun h hh => hdeg h hh
    _ = H.card * 2 := by simp
    _ ≤ 12 := by omega

end MinimalityExtra.SearchFilters
