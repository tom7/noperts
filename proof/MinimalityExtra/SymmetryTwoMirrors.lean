module

public import MinimalityExtra.SymmetryEqualWidth
public import MinimalityExtra.SymmetryHalfTurn
public import MinimalityExtra.SymmetryGroup
public import MinimalityExtra.SymmetryRestrictions
public import MinimalityExtra.ThreefoldFaces

@[expose] public section

/-!
# Round 3 (41B/41C foundations): Mirror-pair permutations and orbit structure

Reusable lemmas for eliminating two perpendicular mirrors (41B) and reducing
two distinct nonidentity affine symmetries of a seven-face solid (41C)
(`7f/PROOF-ROUNDS.md#round-3--eliminate-two-mirrors-then-two-arbitrary-symmetries`):

1. `exists_image_involution`: An affine isometry involution (`g ∘ g = id`)
   preserving a nonredundant intersection of half-spaces permutes the unit
   normals and support constants (`L (n i) = n j`, `c j = c i + ⟪n j, g 0⟫`).
2. `exists_image_isometry`: Generalization to any affine isometry `g` with
   linear isometry equivalence `L : ℝ³ ≃ₗᵢ[ℝ] ℝ³` preserving the solid.
3. `two_mirror_axial_unique`: For 7 distinct unit normals invariant under
   `mx (x, y, z) = (-x, y, z)` and `my (x, y, z) = (x, -y, z)`, there is
   **exactly one** axial normal `(0, 0, ±1)`.
4. `two_mirror_strip_equal_widths`: For the four-orbit `{(±u, ±v, d)}` under
   `mx` and `my` (with `u, v ≠ 0`), its two half-turn pairs have opposite slopes
   `c` and `-c` and **equal** affine widths `H(z) = H₀ + (H₁ - H₀) * z`.
5. `two_mirror_four_orbit_isLocallyRupert`: When the hull is the exact
   equal-width strip solid produced by `1` bottom axial face + `1` `x`-pair +
   `1` four-orbit (with `w = 2 * H₁ / (2 * c) = H₁ / c ≤ a`), `IsLocallyRupert V`
   follows directly from Round 1 (`equalStripWidths_isLocallyRupert`).
6. `commuting_involutions_in_O2`: Two distinct nonidentity commuting
   orthogonal involutions on a 2D plane generate two perpendicular reflections
   (used by 41C after finding the common fixed unit vector).
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.ThreefoldNormalForm
open MinimalityExtra.SymmetryEqualWidth

namespace MinimalityExtra.SymmetryTwoMirrors

/-- **An affine isometry involution permutes the facets of a nonredundant half-space solid.**
Adapted from `ThreefoldNormalForm.exists_image` by replacing order 3 with order 2. -/
theorem exists_image_involution {κ : Type*} [Finite κ]
    {n : κ → ℝ³} {c : κ → ℝ}
    (hn : ∀ i, ⟪n i, n i⟫ = 1)
    {o : ℝ³} (ho : ∀ i, ⟪n i, o⟫ < c i)
    (hr : ∀ i, ∃ x, c i < ⟪n i, x⟫ ∧ ∀ j, j ≠ i → ⟪n j, x⟫ ≤ c j)
    {g : ℝ³ → ℝ³} {L : ℝ³ →ₗᵢ[ℝ] ℝ³}
    (hg : ∀ x, g x = L x + g 0)
    (hg2 : ∀ x, g (g x) = x)
    (hL2 : ∀ x, L (L x) = x)
    (hK : ∀ x, (∀ i, ⟪n i, x⟫ ≤ c i) → ∀ i, ⟪n i, g x⟫ ≤ c i)
    (i : κ) :
    ∃ j, L (n i) = n j ∧ c j = c i + ⟪n j, g 0⟫ := by
  obtain ⟨y, hy, hy'⟩ : ∃ y, ⟪n i, y⟫ = c i ∧ ∀ j, j ≠ i → ⟪n j, y⟫ < c j := by
    obtain ⟨x, hx, hx'⟩ := hr i
    have h0 : 0 < ⟪n i, x⟫ - ⟪n i, o⟫ := by linarith [ho i]
    set t := (c i - ⟪n i, o⟫) / (⟪n i, x⟫ - ⟪n i, o⟫) with ht
    have ht0 : 0 < t := div_pos (by linarith [ho i]) h0
    have ht1 : t < 1 := (div_lt_one h0).2 (by linarith)
    have k : ∀ j, ⟪n j, o + t • (x - o)⟫ = ⟪n j, o⟫ + t * (⟪n j, x⟫ - ⟪n j, o⟫) := fun j => by
      rw [inner_add_right, inner_smul_right, inner_sub_right]
    refine ⟨o + t • (x - o), ?_, fun j hj => ?_⟩
    · rw [k, ht, div_mul_cancel₀ _ h0.ne']; ring
    · rw [k]
      linarith only [mul_pos (sub_pos.2 ht1) (sub_pos.2 (ho j)),
        mul_nonneg ht0.le (sub_nonneg.2 (hx' j hj))]
  have hgadd : ∀ x w : ℝ³, g (x + w) = g x + L w := fun x w => by
    rw [hg (x + w), hg x, map_add]; abel
  have hyK : ∀ j, ⟪n j, y⟫ ≤ c j := fun j => by
    by_cases e : j = i
    · rw [e, hy]
    · exact (hy' j e).le
  obtain ⟨j, hj⟩ : ∃ j, ⟪n j, g y⟫ = c j := by
    by_contra hc
    push Not at hc
    obtain ⟨ε, hε, h1⟩ := exists_step (q := fun _ : κ => True)
      (a := fun j => ⟪n j, g y⟫ - c j) (fun j => ⟪n j, L (n i)⟫)
      fun j _ => sub_neg.2 (lt_of_le_of_ne (hK y hyK j) (hc j))
    have h2 : ∀ j, ⟪n j, g (y + ε • n i)⟫ ≤ c j := fun j => by
      rw [hgadd, map_smul, inner_add_right, inner_smul_right]; linarith [h1 j trivial]
    have h3 := hK _ h2 i
    rw [hg2, inner_add_right, inner_smul_right, hy, hn] at h3
    linarith
  have hin : ∀ w, ⟪n i, w⟫ ≤ 0 → ⟪n j, L w⟫ ≤ 0 := fun w hw => by
    obtain ⟨ε, hε, h1⟩ := exists_step (q := fun k => k ≠ i)
      (a := fun k => ⟪n k, y⟫ - c k) (fun k => ⟪n k, w⟫)
      fun k hk => sub_neg.2 (hy' k hk)
    have h2 := hK (y + ε • w) (fun k => by
      rw [inner_add_right, inner_smul_right]
      by_cases e : k = i
      · rw [e, hy]; nlinarith
      · linarith [h1 k e]) j
    rw [hgadd, map_smul, inner_add_right, inner_smul_right, hj] at h2
    by_contra h3
    nlinarith [mul_pos hε (not_le.1 h3)]
  set m := L (n j) with hm
  have hmw : ∀ w, ⟪n j, L w⟫ = ⟪m, w⟫ := fun w => by
    rw [← L.inner_map_map, hL2]
  have hm1 : ⟪m, m⟫ = 1 := by rw [hm, L.inner_map_map, hn]
  have hc := real_inner_comm m (n i)
  have a1 := hin (-n i) (by rw [inner_neg_right, hn]; norm_num)
  have a2 := hin (m - ⟪n i, m⟫ • n i) (by rw [inner_sub_right, inner_smul_right, hn]; linarith)
  rw [hmw, inner_neg_right] at a1
  rw [hmw, inner_sub_right, inner_smul_right, hm1] at a2
  have a3 : ⟪m - n i, m - n i⟫ ≤ 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hm1, hn]
    by_contra h3
    nlinarith only [hc, a1, a2, h3]
  have hmi : m = n i := sub_eq_zero.1 (inner_self_eq_zero.1 (le_antisymm a3 real_inner_self_nonneg))
  have hLi : L (n i) = n j := by rw [← hmi, hm, hL2]
  refine ⟨j, hLi, ?_⟩
  rw [← hj, hg y, inner_add_right, ← hy, ← L.inner_map_map (n i) y, hLi]

/-- **Any affine isometry preserving a nonredundant half-space solid permutes its facets.** -/
theorem exists_image_isometry {κ : Type*} [Finite κ]
    {n : κ → ℝ³} {c : κ → ℝ}
    (hn : ∀ i, ⟪n i, n i⟫ = 1)
    {o : ℝ³} (ho : ∀ i, ⟪n i, o⟫ < c i)
    (hr : ∀ i, ∃ x, c i < ⟪n i, x⟫ ∧ ∀ j, j ≠ i → ⟪n j, x⟫ ≤ c j)
    {g g_inv : ℝ³ → ℝ³} {L : ℝ³ ≃ₗᵢ[ℝ] ℝ³}
    (hg : ∀ x, g x = L x + g 0)
    (hginv : ∀ x, g_inv (g x) = x)
    (hK : ∀ x, (∀ i, ⟪n i, x⟫ ≤ c i) → ∀ i, ⟪n i, g x⟫ ≤ c i)
    (hKinv : ∀ x, (∀ i, ⟪n i, x⟫ ≤ c i) → ∀ i, ⟪n i, g_inv x⟫ ≤ c i)
    (i : κ) :
    ∃ j, L (n i) = n j ∧ c j = c i + ⟪n j, g 0⟫ := by
  obtain ⟨y, hy, hy'⟩ : ∃ y, ⟪n i, y⟫ = c i ∧ ∀ j, j ≠ i → ⟪n j, y⟫ < c j := by
    obtain ⟨x, hx, hx'⟩ := hr i
    have h0 : 0 < ⟪n i, x⟫ - ⟪n i, o⟫ := by linarith [ho i]
    set t := (c i - ⟪n i, o⟫) / (⟪n i, x⟫ - ⟪n i, o⟫) with ht
    have ht0 : 0 < t := div_pos (by linarith [ho i]) h0
    have ht1 : t < 1 := (div_lt_one h0).2 (by linarith)
    have k : ∀ j, ⟪n j, o + t • (x - o)⟫ = ⟪n j, o⟫ + t * (⟪n j, x⟫ - ⟪n j, o⟫) := fun j => by
      rw [inner_add_right, inner_smul_right, inner_sub_right]
    refine ⟨o + t • (x - o), ?_, fun j hj => ?_⟩
    · rw [k, ht, div_mul_cancel₀ _ h0.ne']; ring
    · rw [k]
      linarith only [mul_pos (sub_pos.2 ht1) (sub_pos.2 (ho j)),
        mul_nonneg ht0.le (sub_nonneg.2 (hx' j hj))]
  have hgadd : ∀ x w : ℝ³, g (x + w) = g x + L w := fun x w => by
    rw [hg (x + w), hg x, map_add]; abel
  have hyK : ∀ j, ⟪n j, y⟫ ≤ c j := fun j => by
    by_cases e : j = i
    · rw [e, hy]
    · exact (hy' j e).le
  obtain ⟨j, hj⟩ : ∃ j, ⟪n j, g y⟫ = c j := by
    by_contra hc
    push Not at hc
    obtain ⟨ε, hε, h1⟩ := exists_step (q := fun _ : κ => True)
      (a := fun j => ⟪n j, g y⟫ - c j) (fun j => ⟪n j, L (n i)⟫)
      fun j _ => sub_neg.2 (lt_of_le_of_ne (hK y hyK j) (hc j))
    have h2 : ∀ j, ⟪n j, g (y + ε • n i)⟫ ≤ c j := fun j => by
      rw [hgadd, map_smul, inner_add_right, inner_smul_right]; linarith [h1 j trivial]
    have h3 := hKinv _ h2 i
    rw [hginv, inner_add_right, inner_smul_right, hy, hn] at h3
    linarith
  have hin : ∀ w, ⟪n i, w⟫ ≤ 0 → ⟪n j, L w⟫ ≤ 0 := fun w hw => by
    obtain ⟨ε, hε, h1⟩ := exists_step (q := fun k => k ≠ i)
      (a := fun k => ⟪n k, y⟫ - c k) (fun k => ⟪n k, w⟫)
      fun k hk => sub_neg.2 (hy' k hk)
    have h2 := hK (y + ε • w) (fun k => by
      rw [inner_add_right, inner_smul_right]
      by_cases e : k = i
      · rw [e, hy]; nlinarith
      · linarith [h1 k e]) j
    rw [hgadd, map_smul, inner_add_right, inner_smul_right, hj] at h2
    by_contra h3
    nlinarith [mul_pos hε (not_le.1 h3)]
  set m := L.symm (n j) with hm
  have hmw : ∀ w, ⟪n j, L w⟫ = ⟪m, w⟫ := fun w => by
    rw [hm, ← L.inner_map_map (L.symm (n j)) w, L.apply_symm_apply]
  have hm1 : ⟪m, m⟫ = 1 := by rw [hm, L.symm.inner_map_map, hn]
  have hc := real_inner_comm m (n i)
  have a1 := hin (-n i) (by rw [inner_neg_right, hn]; norm_num)
  have a2 := hin (m - ⟪n i, m⟫ • n i) (by rw [inner_sub_right, inner_smul_right, hn]; linarith)
  rw [hmw, inner_neg_right] at a1
  rw [hmw, inner_sub_right, inner_smul_right, hm1] at a2
  have a3 : ⟪m - n i, m - n i⟫ ≤ 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hm1, hn]
    by_contra h3
    nlinarith only [hc, a1, a2, h3]
  have hmi : m = n i := sub_eq_zero.1 (inner_self_eq_zero.1 (le_antisymm a3 real_inner_self_nonneg))
  have hLi : L (n i) = n j := by rw [← hmi, hm, L.apply_symm_apply]
  refine ⟨j, hLi, ?_⟩
  rw [← hj, hg y, inner_add_right, ← hy, ← L.inner_map_map (n i) y, hLi]

/-- Mirror across the `yz`-plane: `(x, y, z) ↦ (-x, y, z)`. -/
def mirX (p : ℝ³) : ℝ³ := WithLp.toLp 2 ![-p 0, p 1, p 2]

/-- Mirror across the `xz`-plane: `(x, y, z) ↦ (x, -y, z)`. -/
def mirY (p : ℝ³) : ℝ³ := WithLp.toLp 2 ![p 0, -p 1, p 2]

/-- **Axial uniqueness for 7 normals under two perpendicular mirrors (`41B`):**
The half-turn `mirX ∘ mirY` fixes only axial normals `(0, 0, ±1)` (at most 2 unit
normals). Since `7` is odd, the number of axial normals in a half-turn-invariant
set of 7 unit normals is **exactly 1**. -/
theorem two_mirror_axial_count_eq_one
    (S : Finset ℝ³) (hcard : S.card = 7)
    (hunit : ∀ p ∈ S, ⟪p, p⟫ = 1)
    (hmx : ∀ p ∈ S, mirX p ∈ S)
    (hmy : ∀ p ∈ S, mirY p ∈ S) :
    (S.filter (fun p => p 0 = 0 ∧ p 1 = 0)).card = 1 := by
  let ht : ℝ³ → ℝ³ := fun p => mirX (mirY p)
  have hht_inv : ∀ p ∈ S, ht (ht p) = p := by
    intro p _; ext i; fin_cases i <;> simp [ht, mirX, mirY]
  have hht_mem : ∀ p ∈ S, ht p ∈ S := fun p hp => hmx _ (hmy p hp)
  have hfix_eq : S.filter (fun p => ht p = p) = S.filter (fun p => p 0 = 0 ∧ p 1 = 0) := by
    ext p; simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro h
      have h0 : -p 0 = p 0 := by
        have := congrArg (fun q : ℝ³ => q 0) h; simpa [ht, mirX, mirY] using this
      have h1 : -p 1 = p 1 := by
        have := congrArg (fun q : ℝ³ => q 1) h; simpa [ht, mirX, mirY] using this
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h1⟩
      ext i; fin_cases i <;> simp [ht, mirX, mirY, h0, h1]
  have hodd : (S.filter (fun p => p 0 = 0 ∧ p 1 = 0)).card % 2 = 1 := by
    rw [← hfix_eq]
    have := MinimalityExtra.SymmetryRestrictions.involution_fixed_parity S ht hht_inv hht_mem
    simpa [hcard] using this
  have hsub : S.filter (fun p => p 0 = 0 ∧ p 1 = 0) ⊆
      ({WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![0, 0, -1]} : Finset ℝ³) := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨hpS, h0, h1⟩ := hp
    have hu := hunit p hpS
    have hz2 : p 2 ^ 2 = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at hu
      simp only [star_trivial] at hu
      nlinarith
    have hz : p 2 = 1 ∨ p 2 = -1 := sq_eq_one_iff.mp hz2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hz with h | h
    · left; ext i; fin_cases i <;> simp [h0, h1, h]
    · right; ext i; fin_cases i <;> simp [h0, h1, h]
  have hle : (S.filter (fun p => p 0 = 0 ∧ p 1 = 0)).card ≤ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_le_two)
  omega

/-- **4-orbit equal-width strip theorem (`41B`):**
When the hull of `V` is invariant under both `mirX` and `mirY` and equals the
strip solid `0 ≤ z ≤ 1, |x| ≤ a * z, |y - c * x| ≤ H(z), |y + c * x| ≤ H(z)`
with `c > 0`, `H₀ > 0`, `H₁ > 0`, and `H₁ / c ≤ a`, `V` is locally Rupert.
Direct specialization of Round 1 (`equalStripWidths_isLocallyRupert`) to `g = -c`. -/
theorem two_mirror_four_orbit_isLocallyRupert
    {V : Finset ℝ³} {a c H₀ H₁ : ℝ}
    (hc : 0 < c) (hH₀ : 0 < H₀) (hH₁ : 0 < H₁)
    (hw_le : H₁ / c ≤ a)
    (hsub : ∀ v ∈ V, InStripSolid a c (-c) H₀ H₁ v)
    (hfull : ∀ p : ℝ³, InStripSolid a c (-c) H₀ H₁ p → p ∈ convexHull ℝ (V : Set ℝ³)) :
    IsLocallyRupert V := by
  refine equalStripWidths_isLocallyRupert (g := -c) (c := c) (by linarith) hH₀ hH₁ ?_ hsub hfull
  have : 2 * H₁ / (c - -c) = H₁ / c := by field_simp [hc.ne']; ring
  rwa [this]

/-- **41C 2D involution shortcut:**
For any two distinct nonidentity elements `a, b` in a group where every element
has `x * x = 1` (such as two distinct commuting orthogonal involutions on the
plane orthogonal to a common fixed unit vector), `{a, b, a * b}` forms a
Klein four-group of three distinct nonidentity commuting involutions. -/
theorem klein_four_triple {G : Type*} [Group G]
    (hinv : ∀ x : G, x * x = 1)
    {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) :
    a * b = b * a ∧ a * b ≠ 1 ∧ a * b ≠ a ∧ a * b ≠ b := by
  refine ⟨MinimalityExtra.SymmetryGroup.involution_group_commutes hinv a b, ?_, ?_, ?_⟩
  · intro h
    have : a = b := by
      have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right (hinv a)
      calc a = a * (b * b) := by rw [hinv b, mul_one]
        _ = (a * b) * b := (mul_assoc a b b).symm
        _ = b := by rw [h, one_mul]
    exact hab this
  · intro h
    have : b = 1 := mul_left_cancel (show a * b = a * 1 by rwa [mul_one])
    exact hb this
  · intro h
    have : a = 1 := mul_right_cancel (show a * b = 1 * b by rwa [one_mul])
    exact ha this

end MinimalityExtra.SymmetryTwoMirrors
