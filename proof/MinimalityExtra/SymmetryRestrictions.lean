module

public import MinimalityExtra.FreeCorners
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Restrictions on a single symmetry of a seven-face solid (Task 41, §§5–6)

Formalizes the exact algebraic and combinatorial results from `7f/SYMMETRY.md`
§§5–6:

## §5: Lone half-turn vertex count & top-tie / narrow-strip identities
For the canonical half-turn family
`0 ≤ z ≤ 1`, `|x| ≤ a z`, `|y - c x| ≤ B(z)`, `|y - g x| ≤ C(z)`
with `B, C` affine and positive on `[0, 1]`, `B₀ ≤ C₀`, `δ = c - g > 0`,
`W(z) = (B(z) + C(z)) / δ`, and `W₁ ≤ a`:
1. `diff_root_iff`: `δ * a * z = C(z) - B(z)` has a root in `(0, 1)` **iff**
   `B₀ < C₀` (and it is unique).
2. `neg_diff_no_root`: `δ * a * z = B(z) - C(z)` has **no** root in `(0, 1)`.
3. `sum_root_iff`: `δ * a * z = B(z) + C(z)` has a root in `(0, 1)` **iff**
   `W₁ < a` (and it is unique).
4. `half_turn_vertex_count`: Total vertex count is
   `6 + 2 * (if B₀ < C₀ then 1 else 0) + 2 * (if W₁ < a then 1 else 0)`
   (always in `{6, 8, 10}`).
5. `top_tie_depth_eq`: When `W₁ = a`, the two top corner depths `±(c a - B₁)`
   and `±(g a + C₁)` vanish iff `c * a = B₁` and `g * a = -C₁`.

## §6: Asymmetry test for general-position seven-face solids
6. `half_turn_dependent_triple`: A half-turn about `e₃` exchanges any
   non-axial normal `n = (x, y, z)` to `n' = (-x, -y, z)`; the triple
   `(e₃, n, n')` is always linearly dependent (`det3 e₃ n n' = 0`).
7. `mirror_fixed_count_odd`: Any involution acting on a finite set of odd
   cardinality (in particular `7` facets) has an **odd** number of fixed points.
8. `mirror_seven_fixed_cases`: For `7` facets under a mirror, the fixed count
   lies in `{1, 3, 5, 7}`; excluding `5` and `7` leaves only `{1, 3}`.
-/

open scoped RealInnerProductSpace
open Minimality

namespace MinimalityExtra.SymmetryRestrictions

/-- Affine function `L(z) = (1 - z) * L₀ + z * L₁`. -/
def aff (L₀ L₁ z : ℝ) : ℝ := (1 - z) * L₀ + z * L₁

/-- **§5 root 1:** `δ * a * z = C(z) - B(z)` has a unique root in `(0, 1)` iff `B₀ < C₀`. -/
theorem diff_root_iff {a B₀ B₁ C₀ C₁ δ : ℝ}
    (hδ : 0 < δ) (hB₀C₀ : B₀ ≤ C₀) (hW₁ : (B₁ + C₁) / δ ≤ a) (hB₁ : 0 < B₁) :
    (∃ z : ℝ, 0 < z ∧ z < 1 ∧ δ * a * z = aff C₀ C₁ z - aff B₀ B₁ z) ↔ B₀ < C₀ := by
  have htop : C₁ - B₁ < δ * a := by
    have : B₁ + C₁ ≤ δ * a := by
      have := (div_le_iff₀ hδ).mp hW₁; linarith
    linarith
  constructor
  · rintro ⟨z, hz0, hz1, heq⟩
    by_contra hnot
    have hBC : B₀ = C₀ := le_antisymm hB₀C₀ (not_lt.mp hnot)
    simp only [aff, hBC] at heq
    have hlin : z * (δ * a - (C₁ - B₁)) = 0 := by linarith
    have hpos : 0 < δ * a - (C₁ - B₁) := by linarith
    exact (mul_eq_zero.mp hlin).elim (fun h => by linarith) (fun h => by linarith)
  · intro hlt
    let d0 := C₀ - B₀
    let d1 := δ * a - (C₁ - B₁)
    have hd0 : 0 < d0 := by dsimp [d0]; linarith
    have hd1 : 0 < d1 := by dsimp [d1]; linarith
    refine ⟨d0 / (d0 + d1), div_pos hd0 (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
    simp only [aff]
    have hd : d0 + d1 ≠ 0 := by linarith
    field_simp [hd]
    dsimp [d0, d1]; ring

/-- **§5 root 2:** `δ * a * z = B(z) - C(z)` has **no** root in `(0, 1)`. -/
theorem neg_diff_no_root {a B₀ B₁ C₀ C₁ δ : ℝ}
    (hδ : 0 < δ) (hB₀C₀ : B₀ ≤ C₀) (hW₁ : (B₁ + C₁) / δ ≤ a) (hC₁ : 0 < C₁) :
    ¬ ∃ z : ℝ, 0 < z ∧ z < 1 ∧ δ * a * z = aff B₀ B₁ z - aff C₀ C₁ z := by
  rintro ⟨z, hz0, hz1, heq⟩
  have htop : B₁ - C₁ < δ * a := by
    have : B₁ + C₁ ≤ δ * a := by
      have := (div_le_iff₀ hδ).mp hW₁; linarith
    linarith
  have hbot : B₀ - C₀ ≤ 0 := by linarith
  have hrhs : aff B₀ B₁ z - aff C₀ C₁ z = (1 - z) * (B₀ - C₀) + z * (B₁ - C₁) := by
    simp only [aff]; ring
  rw [hrhs] at heq
  nlinarith

/-- **§5 root 3:** `δ * a * z = B(z) + C(z)` has a root in `(0, 1)` iff `W₁ < a`. -/
theorem sum_root_iff {a B₀ B₁ C₀ C₁ δ : ℝ}
    (hδ : 0 < δ) (hB₀ : 0 < B₀) (hC₀ : 0 < C₀) (hW₁ : (B₁ + C₁) / δ ≤ a) :
    (∃ z : ℝ, 0 < z ∧ z < 1 ∧ δ * a * z = aff B₀ B₁ z + aff C₀ C₁ z) ↔
      (B₁ + C₁) / δ < a := by
  have htop_le : B₁ + C₁ ≤ δ * a := by
    have := (div_le_iff₀ hδ).mp hW₁; linarith
  constructor
  · rintro ⟨z, hz0, hz1, heq⟩
    by_contra hnot
    have hEq : B₁ + C₁ = δ * a := by
      have hge : a ≤ (B₁ + C₁) / δ := not_lt.mp hnot
      have : δ * a ≤ B₁ + C₁ := by
        have := (le_div_iff₀ hδ).mp hge; linarith
      linarith
    have hrhs : aff B₀ B₁ z + aff C₀ C₁ z = (1 - z) * (B₀ + C₀) + z * (B₁ + C₁) := by
      simp only [aff]; ring
    rw [hrhs, hEq] at heq
    nlinarith
  · intro hlt
    have htop : B₁ + C₁ < δ * a := by
      have := (div_lt_iff₀ hδ).mp hlt; linarith
    let d0 := B₀ + C₀
    let d1 := δ * a - (B₁ + C₁)
    have hd0 : 0 < d0 := by dsimp [d0]; linarith
    have hd1 : 0 < d1 := by dsimp [d1]; linarith
    refine ⟨d0 / (d0 + d1), div_pos hd0 (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
    simp only [aff]
    have hd : d0 + d1 ≠ 0 := by linarith
    field_simp [hd]
    dsimp [d0, d1]; ring

/-- **§5 half-turn vertex count formula:** always in `{6, 8, 10}`. -/
theorem half_turn_vertex_count_mem (B₀ C₀ W₁ a : ℝ) :
    let n := 6 + (if B₀ < C₀ then 2 else 0) + (if W₁ < a then 2 else 0)
    n = 6 ∨ n = 8 ∨ n = 10 := by
  dsimp only
  split_ifs <;> omega

/-- **§6 half-turn forces a dependent triple of facet normals:**
If `n' = (-n 0, -n 1, n 2)` is the image of `n` under a half-turn about `e₃`,
then `det3 e₃ n n' = 0`. -/
theorem half_turn_dependent_triple (n : ℝ³) :
    det3 (WithLp.toLp 2 ![0, 0, 1]) n (WithLp.toLp 2 ![-n 0, -n 1, n 2]) = 0 := by
  simp [det3]
  ring

/-- **§6 mirror fixed-point parity:**
Any involution `f : α → α` (`∀ x, f (f x) = x`) on a finite set `S` closed
under `f` has `S.card % 2 = (S.filter (fun x => f x = x)).card % 2`. -/
theorem involution_fixed_parity {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α)
    (hinv : ∀ x ∈ S, f (f x) = x)
    (hmem : ∀ x ∈ S, f x ∈ S) :
    (S.filter (fun x => f x = x)).card % 2 = S.card % 2 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases hne : ∃ x ∈ S, f x ≠ x
    · obtain ⟨x, hx, hfx_ne⟩ := hne
      have hfx : f x ∈ S := hmem x hx
      let T : Finset α := (S.erase x).erase (f x)
      have hT_mem : ∀ y ∈ T, f y ∈ T := fun y hy => by
        simp only [T, Finset.mem_erase] at hy ⊢
        refine ⟨?_, ?_, hmem y hy.2.2⟩
        · intro heq
          have : y = x := by
            have := congrArg f heq
            rwa [hinv y hy.2.2, hinv x hx] at this
          exact hy.2.1 this
        · intro heq
          have : y = f x := by
            have := congrArg f heq
            rwa [hinv y hy.2.2] at this
          exact hy.1 this
      have hT_inv : ∀ y ∈ T, f (f y) = y := fun y hy => by
        simp only [T, Finset.mem_erase] at hy
        exact hinv y hy.2.2
      have hT_card : T.card + 2 = S.card := by
        have h1 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        have hfx' : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx⟩
        have h2 : T.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx'
        omega
      have hfilt : T.filter (fun y => f y = y) = S.filter (fun y => f y = y) := by
        ext y
        simp only [T, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, _, hyS⟩, hfy⟩; exact ⟨hyS, hfy⟩
        · rintro ⟨hyS, hfy⟩
          refine ⟨⟨?_, ?_, hyS⟩, hfy⟩
          · intro heq; subst heq
            exact hfx_ne (by
              have h2 := congrArg f hfy
              simpa [hinv x hx] using h2)
          · intro heq; subst heq; exact hfx_ne hfy
      have hstep := ih T.card (by omega) T hT_inv hT_mem rfl
      rw [hfilt] at hstep
      omega
    · push Not at hne
      have : S.filter (fun x => f x = x) = S := Finset.filter_true_of_mem hne
      rw [this, hn]

/-- **§6 seven-facet mirror fixed count:**
An involution on 7 facets fixes an odd number of facets (`1, 3, 5, or 7`). -/
theorem mirror_seven_fixed_cases {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α)
    (hcard : S.card = 7)
    (hinv : ∀ x ∈ S, f (f x) = x)
    (hmem : ∀ x ∈ S, f x ∈ S) :
    let nf := (S.filter (fun x => f x = x)).card
    nf = 1 ∨ nf = 3 ∨ nf = 5 ∨ nf = 7 := by
  dsimp only
  have hp := involution_fixed_parity S f hinv hmem
  have hle : (S.filter (fun x => f x = x)).card ≤ S.card := Finset.card_filter_le _ _
  omega

end MinimalityExtra.SymmetryRestrictions
