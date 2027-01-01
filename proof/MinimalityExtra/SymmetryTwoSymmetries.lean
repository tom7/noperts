module

public import MinimalityExtra.SymmetryTwoMirrors
public import MinimalityExtra.SymmetryRestrictions
public import MinimalityExtra.SymmetryGroup
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Round 3 (41B/41C): Common fixed points, orbit decompositions, and order-5/7 counts

Completes the finite-group and orbit-counting lemmas from `7f/PROOF-ROUNDS.md`
(Round 3 · 41B and 41C):

1. `commuting_involutions_common_fix`: Two commuting involutions acting on a
   finite set of odd cardinality (in particular `7` facet normals) share at
   least one fixed element.
2. `two_mirror_orbit_counts`: Under two perpendicular mirrors, `1` axial normal
   leaves `6` non-axial normals partitioned into `n₂` pairs and `n₄` 4-orbits,
   forcing `(n₂, n₄) = (3, 0)` or `(n₂, n₄) = (1, 1)`.
3. `two_mirror_orbit_card_two_or_four`: Any non-axial unit normal `(x, y, z)`
   with `(x, y) ≠ (0, 0)` has `{p, mirX p, mirY p, mirX (mirY p)}` of exact
   cardinality `2` (if `x = 0` or `y = 0`) or `4` (if `x ≠ 0` and `y ≠ 0`).
4. `order_five_forces_two_axial`: If `m * 5 + s = 7` with `s ≤ 2`, then
   `m = 1` and `s = 2` (one 5-orbit and two antipodal axial normals).
5. `order_four_perm_seven_has_fix`: If `m₁ * 1 + m₂ * 2 + m₄ * 4 = 7`,
   then `m₁ ≥ 1` (a permutation of order dividing `4` on `7` elements always
   has at least one fixed point).
-/

open scoped RealInnerProductSpace
open Minimality
open MinimalityExtra.SymmetryRestrictions
open MinimalityExtra.SymmetryTwoMirrors

namespace MinimalityExtra.SymmetryTwoSymmetries

/-- **41C common fixed point:**
If two involutions `f₁, f₂` preserve a finite set `S` of odd cardinality and
commute on `S`, then they share a common fixed point in `S`. -/
theorem commuting_involutions_common_fix {α : Type*} [DecidableEq α]
    (S : Finset α) (hodd : S.card % 2 = 1)
    (f₁ f₂ : α → α)
    (hinv₁ : ∀ x ∈ S, f₁ (f₁ x) = x) (hmem₁ : ∀ x ∈ S, f₁ x ∈ S)
    (hinv₂ : ∀ x ∈ S, f₂ (f₂ x) = x) (hmem₂ : ∀ x ∈ S, f₂ x ∈ S)
    (hcomm : ∀ x ∈ S, f₁ (f₂ x) = f₂ (f₁ x)) :
    ∃ x ∈ S, f₁ x = x ∧ f₂ x = x := by
  let F := S.filter (fun x => f₁ x = x)
  have hF_odd : F.card % 2 = 1 := by
    rw [involution_fixed_parity S f₁ hinv₁ hmem₁, hodd]
  have hF_mem₂ : ∀ x ∈ F, f₂ x ∈ F := by
    intro x hx
    simp only [F, Finset.mem_filter] at hx ⊢
    refine ⟨hmem₂ x hx.1, ?_⟩
    rw [hcomm x hx.1, hx.2]
  have hF_inv₂ : ∀ x ∈ F, f₂ (f₂ x) = x := by
    intro x hx
    exact hinv₂ x (Finset.mem_filter.mp hx).1
  let G := F.filter (fun x => f₂ x = x)
  have hG_odd : G.card % 2 = 1 := by
    rw [involution_fixed_parity F f₂ hF_inv₂ hF_mem₂, hF_odd]
  have hG_ne : G.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hG_ne
  simp only [G, F, Finset.mem_filter] at hx
  exact ⟨x, hx.1.1, hx.1.2, hx.2⟩

/-- **41B orbit decomposition arithmetic:**
With 1 axial normal and 6 non-axial normals partitioned into `n₂` orbits of
size 2 and `n₄` orbits of size 4, `(n₂, n₄)` is either `(3, 0)` or `(1, 1)`. -/
theorem two_mirror_orbit_counts {n₂ n₄ : ℕ} (h : 2 * n₂ + 4 * n₄ = 6) :
    (n₂ = 3 ∧ n₄ = 0) ∨ (n₂ = 1 ∧ n₄ = 1) := by
  omega

/-- **41B exact orbit size under `{id, mirX, mirY, mirX ∘ mirY}`:**
For a non-axial point `p` (`p 0 ≠ 0 ∨ p 1 ≠ 0`), its orbit has size `4` if
both `p 0 ≠ 0` and `p 1 ≠ 0`, and size `2` otherwise. -/
theorem two_mirror_orbit_card (p : ℝ³) (hna : p 0 ≠ 0 ∨ p 1 ≠ 0) :
    let orb : Finset ℝ³ :=
      {p, SymmetryTwoMirrors.mirX p, SymmetryTwoMirrors.mirY p,
       SymmetryTwoMirrors.mirX (SymmetryTwoMirrors.mirY p)}
    (p 0 ≠ 0 ∧ p 1 ≠ 0 → orb.card = 4) ∧
    ((p 0 = 0 ∨ p 1 = 0) → orb.card = 2) := by
  dsimp only
  have hne_of_coord : ∀ {a b : ℝ³} (i : Fin 3), a i ≠ b i → a ≠ b :=
    fun i h heq => h (congrArg (fun q : ℝ³ => q i) heq)
  constructor
  · rintro ⟨h0, h1⟩
    have h_p_mx : p ≠ SymmetryTwoMirrors.mirX p :=
      hne_of_coord 0 (fun h => h0 (by simp [SymmetryTwoMirrors.mirX] at h; linarith))
    have h_p_my : p ≠ SymmetryTwoMirrors.mirY p :=
      hne_of_coord 1 (fun h => h1 (by simp [SymmetryTwoMirrors.mirY] at h; linarith))
    have h_p_ht : p ≠ SymmetryTwoMirrors.mirX (SymmetryTwoMirrors.mirY p) :=
      hne_of_coord 0 (fun h => h0 (by simp [SymmetryTwoMirrors.mirX, SymmetryTwoMirrors.mirY] at h; linarith))
    have h_mx_my : SymmetryTwoMirrors.mirX p ≠ SymmetryTwoMirrors.mirY p :=
      hne_of_coord 0 (fun h => h0 (by simp [SymmetryTwoMirrors.mirX, SymmetryTwoMirrors.mirY] at h; linarith))
    have h_mx_ht : SymmetryTwoMirrors.mirX p ≠ SymmetryTwoMirrors.mirX (SymmetryTwoMirrors.mirY p) :=
      hne_of_coord 1 (fun h => h1 (by simp [SymmetryTwoMirrors.mirX, SymmetryTwoMirrors.mirY] at h; linarith))
    have h_my_ht : SymmetryTwoMirrors.mirY p ≠ SymmetryTwoMirrors.mirX (SymmetryTwoMirrors.mirY p) :=
      hne_of_coord 0 (fun h => h0 (by simp [SymmetryTwoMirrors.mirX, SymmetryTwoMirrors.mirY] at h; linarith))
    simp [Finset.card_insert_of_notMem, h_p_mx, h_p_my, h_p_ht, h_mx_my, h_mx_ht, h_my_ht]
  · intro hor
    rcases hor with h0 | h1
    · have h1' : p 1 ≠ 0 := hna.resolve_left (not_not.mpr h0)
      have hmx_eq : SymmetryTwoMirrors.mirX p = p := by
        ext i; fin_cases i <;> simp [SymmetryTwoMirrors.mirX, h0]
      have hht_eq : SymmetryTwoMirrors.mirX (SymmetryTwoMirrors.mirY p) = SymmetryTwoMirrors.mirY p := by
        ext i; fin_cases i <;> simp [SymmetryTwoMirrors.mirX, SymmetryTwoMirrors.mirY, h0]
      have h_p_my : p ≠ SymmetryTwoMirrors.mirY p :=
        hne_of_coord 1 (fun h => h1' (by simp [SymmetryTwoMirrors.mirY] at h; linarith))
      rw [hmx_eq, hht_eq]
      have hset : ({p, p, SymmetryTwoMirrors.mirY p, SymmetryTwoMirrors.mirY p} : Finset ℝ³) =
          {p, SymmetryTwoMirrors.mirY p} := by ext q; simp
      rw [hset, Finset.card_pair h_p_my]
    · have h0' : p 0 ≠ 0 := hna.resolve_right (not_not.mpr h1)
      have hmy_eq : SymmetryTwoMirrors.mirY p = p := by
        ext i; fin_cases i <;> simp [SymmetryTwoMirrors.mirY, h1]
      have h_p_mx : p ≠ SymmetryTwoMirrors.mirX p :=
        hne_of_coord 0 (fun h => h0' (by simp [SymmetryTwoMirrors.mirX] at h; linarith))
      rw [hmy_eq]
      have hset : ({p, SymmetryTwoMirrors.mirX p, p, SymmetryTwoMirrors.mirX p} : Finset ℝ³) =
          {p, SymmetryTwoMirrors.mirX p} := by ext q; simp
      rw [hset, Finset.card_pair h_p_mx]

/-- **41C order-5 orbit count:**
On 7 facet normals with at most 2 axial singletons, an order-5 rotation forces
1 orbit of size 5 and 2 axial singletons (`m = 1, s = 2`). -/
theorem order_five_forces_two_axial {m s : ℕ} (hs : s ≤ 2) (heq : m * 5 + s = 7) :
    m = 1 ∧ s = 2 := by
  omega

/-- **41C order-4 permutation on 7 elements must fix at least one element:**
If 7 elements are partitioned into cycles of lengths 1, 2, and 4, there is at
least one fixed point (`m₁ ≥ 1`). -/
theorem order_four_perm_seven_has_fix {m₁ m₂ m₄ : ℕ}
    (heq : m₁ + 2 * m₂ + 4 * m₄ = 7) :
    1 ≤ m₁ := by
  omega

end MinimalityExtra.SymmetryTwoSymmetries
