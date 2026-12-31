module

public import MinimalityExtra.DepthSeparated
public import MinimalityExtra.FreeCorners
public import MinimalityExtra.SlidingSides

@[expose] public section

/-!
# Necessary negative-depth inequality at a triangle crossing (Task 39, step 1)

Formalizes the exact six-corner hand proof from
`7f/review-night/REPORT.md#a-necessary-depth-inequality`:

Given a viewing direction `u`, depth coordinate `z(y) = ⟪u, y - B⟫`,
direction `w = C - X`, lift `L` of depth `h` on the edge `EF` parallel to `u`,
and apex `A`, define the rigid velocity
```
v(ε, y) = cross (cross u w - ε • u) (y - L) + ε ^ 2 • (A - L).
```
1. `negDepthVel_dot_eq`: For any screen normal `m` with `⟪m, u⟫ = 0`,
   ```
   ⟪m, v(ε, y)⟫ = (⟪u, y - L⟫) * ⟪m, w⟫
                 + ε * ⟪m, cross (y - L) u⟫
                 + ε ^ 2 * ⟪m, A - L⟫.
   ```
2. `xc_C_coeff_eq`: Since `E - L` is parallel to `u`,
   `⟪m, cross (C - L) u⟫ = ⟪m, cross (C - E) u⟫`.
3. `xc_X_coeff_eq`: On side `XC` with `m = cross u w` and `w = C - X`,
   `⟪m, cross (X - L) u⟫ = ⟪m, cross (C - E) u⟫ + ‖cross u w‖ ^ 2`.
4. `exists_eps_pos_quad_row`: Each of the three contact classes
   (`c₀ > 0`, `c₀ = 0 ∧ c₁ > 0`, `c₀ = 0 ∧ c₁ = 0 ∧ c₂ > 0`) is strictly
   positive on some open interval `(0, ε₀)`.
5. `exists_eps_pos_neg_depth_family`: A single `ε₀ > 0` makes every contact
   in a finite family strictly positive simultaneously.
6. `depth_ineq_of_closed`: **Main theorem.** If every lift `L` of depth `h`
   strictly between `max lo (z A)` and `min 0 (z X)` is closed (no `ε > 0`
   makes all 12 contacts strictly inward), then `min 0 (z X) ≤ z A`.
-/

open scoped RealInnerProductSpace
open Finset Minimality

namespace MinimalityExtra.NegativeDepth

/-- The rigid velocity `v(ε, y) = cross (cross u w - ε • u) (y - L) + ε² • (A - L)`. -/
noncomputable def negDepthVel (u w L A : ℝ³) (ε : ℝ) (y : ℝ³) : ℝ³ :=
  cross (cross u w - ε • u) (y - L) + (ε ^ 2) • (A - L)

/-- **Exact quadratic expansion of inward normal velocity** against any
screen normal `m` orthogonal to the view `u`. -/
theorem negDepthVel_dot_eq {u w L A y m : ℝ³} {ε : ℝ} (hmu : ⟪m, u⟫ = 0) :
    ⟪m, negDepthVel u w L A ε y⟫ =
      ⟪u, y - L⟫ * ⟪m, w⟫ + ε * ⟪m, cross (y - L) u⟫ + ε ^ 2 * ⟪m, A - L⟫ := by
  have hcr : cross (cross u w - ε • u) (y - L) =
      (⟪u, y - L⟫ • w + ε • cross (y - L) u) - ⟪w, y - L⟫ • u := by
    ext i
    fin_cases i <;>
      simp [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] <;>
      ring
  unfold negDepthVel
  rw [hcr, inner_add_right, inner_sub_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, hmu, mul_zero, sub_zero]

/-- On side `XC`, shifting the basepoint along the parallel edge `E - L = t • u`
leaves the linear-in-`ε` coefficient at `C` unchanged. -/
theorem xc_C_coeff_eq {m C L E u : ℝ³} {t : ℝ} (hpar : E - L = t • u) :
    ⟪m, cross (C - L) u⟫ = ⟪m, cross (C - E) u⟫ := by
  have hsub : C - L = (C - E) + t • u := by rw [← hpar]; abel
  have hcr : cross ((C - E) + t • u) u = cross (C - E) u := by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  rw [hsub, hcr]

/-- On side `XC` (`w = C - X`, `m = cross u w`), the linear-in-`ε` coefficient
at `X` exceeds the coefficient at `C` by `‖cross u w‖² ≥ 0`. -/
theorem xc_X_coeff_eq {C X L E u w : ℝ³} {t : ℝ}
    (hw : w = C - X) (hpar : E - L = t • u) :
    ⟪cross u w, cross (X - L) u⟫ =
      ⟪cross u w, cross (C - E) u⟫ + ‖cross u w‖ ^ 2 := by
  have hsub : X - L = (C - L) - w := by rw [hw]; abel
  have hcr : cross ((C - L) - w) u = cross (C - L) u + cross u w := by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  rw [hsub, hcr, inner_add_right, xc_C_coeff_eq hpar, real_inner_self_eq_norm_sq]

/-- A single quadratic `c₀ + ε c₁ + ε² c₂` is strictly positive on some `(0, ε₀)`
whenever its first nonzero coefficient is positive. -/
theorem exists_eps_pos_quad (c₀ c₁ c₂ : ℝ)
    (h : 0 < c₀ ∨ (c₀ = 0 ∧ 0 < c₁) ∨ (c₀ = 0 ∧ c₁ = 0 ∧ 0 < c₂)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      0 < c₀ + ε * c₁ + ε ^ 2 * c₂ := by
  rcases h with h0 | ⟨rfl, h1⟩ | ⟨rfl, rfl, h2⟩
  · let B := |c₁| + |c₂| + 1
    have hB : 0 < B := by positivity
    refine ⟨min 1 (c₀ / (2 * B)), lt_min one_pos (div_pos h0 (by linarith)), fun ε hε0 hε => ?_⟩
    have hε1 : ε < 1 := lt_of_lt_of_le hε (min_le_left _ _)
    have hεB : ε < c₀ / (2 * B) := lt_of_lt_of_le hε (min_le_right _ _)
    have hk1 : -(ε * |c₁|) ≤ ε * c₁ := by have := neg_abs_le c₁; nlinarith
    have hk2 : -(ε * |c₂|) ≤ ε ^ 2 * c₂ := by
      have hsq : ε ^ 2 ≤ ε := by nlinarith
      have := neg_abs_le c₂
      nlinarith [abs_nonneg c₂]
    have hmul : ε * (2 * B) < c₀ := (lt_div_iff₀ (by linarith : 0 < 2 * B)).mp hεB
    dsimp only [B] at hmul
    nlinarith
  · let B := |c₂| + 1
    have hB : 0 < B := by positivity
    refine ⟨c₁ / (2 * B), div_pos h1 (by linarith), fun ε hε0 hε => ?_⟩
    have hk2 : -(ε * B) ≤ ε * c₂ := by
      have := neg_abs_le c₂
      dsimp only [B]; nlinarith
    have hmul : ε * (2 * B) < c₁ := (lt_div_iff₀ (by linarith : 0 < 2 * B)).mp hε
    nlinarith
  · refine ⟨1, one_pos, fun ε hε0 _ => ?_⟩
    nlinarith [pow_pos hε0 2]

/-- **Common positive `ε` interval for a finite family of contact rows.** -/
theorem exists_eps_pos_neg_depth_family {ι : Type*} [Fintype ι]
    (u w L A : ℝ³) (x m : ι → ℝ³)
    (hmu : ∀ i, ⟪m i, u⟫ = 0)
    (hrow : ∀ i,
      0 < ⟪u, x i - L⟫ * ⟪m i, w⟫ ∨
      (⟪u, x i - L⟫ * ⟪m i, w⟫ = 0 ∧ 0 < ⟪m i, cross (x i - L) u⟫) ∨
      (⟪u, x i - L⟫ * ⟪m i, w⟫ = 0 ∧ ⟪m i, cross (x i - L) u⟫ = 0 ∧ 0 < ⟪m i, A - L⟫)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (i : ι) (ε : ℝ), 0 < ε → ε < ε₀ →
      0 < ⟪m i, negDepthVel u w L A ε (x i)⟫ := by
  classical
  have hex : ∀ i : ι, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      0 < ⟪m i, negDepthVel u w L A ε (x i)⟫ := by
    intro i
    obtain ⟨ε₀, hε₀, hpos⟩ := exists_eps_pos_quad
      (⟪u, x i - L⟫ * ⟪m i, w⟫) (⟪m i, cross (x i - L) u⟫) (⟪m i, A - L⟫) (hrow i)
    exact ⟨ε₀, hε₀, fun ε h0 hlt => by rw [negDepthVel_dot_eq (hmu i)]; exact hpos ε h0 hlt⟩
  choose εf hε_pos hε using hex
  by_cases hne : Nonempty ι
  · let s := Finset.univ.image εf
    have hs_ne : s.Nonempty := Finset.univ_nonempty.image εf
    refine ⟨s.min' hs_ne, ?_, fun i ε h0 hlt =>
      hε i ε h0 (lt_of_lt_of_le hlt (Finset.min'_le s (εf i) (Finset.mem_image_of_mem εf (Finset.mem_univ i))))⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem s hs_ne)
    rw [← hi]; exact hε_pos i
  · exact ⟨1, one_pos, fun i => (hne ⟨i⟩).elim⟩

/-- **Necessary negative-depth inequality (Task 39, step 1):**
Suppose `lo < min 0 (z X)` and `z(y) = ⟪u, y - B⟫`.
If for every depth `h` strictly between `max lo (z A)` and `min 0 (z X)` the
chosen lift `L` admits no `ε > 0` making every contact strictly inward under
`negDepthVel u w L A ε`, then `min 0 (z X) ≤ z A`. -/
theorem depth_ineq_of_closed {ι : Type*} [Fintype ι]
    (u w B A X : ℝ³) (lo : ℝ)
    (hlo : lo < min 0 ⟪u, X - B⟫)
    (hclosed : ∀ h : ℝ, max lo ⟪u, A - B⟫ < h → h < min 0 ⟪u, X - B⟫ →
      ∃ (L : ℝ³) (x m : ι → ℝ³),
        (∀ i, ⟪m i, u⟫ = 0) ∧
        (∀ i,
          0 < ⟪u, x i - L⟫ * ⟪m i, w⟫ ∨
          (⟪u, x i - L⟫ * ⟪m i, w⟫ = 0 ∧ 0 < ⟪m i, cross (x i - L) u⟫) ∨
          (⟪u, x i - L⟫ * ⟪m i, w⟫ = 0 ∧ ⟪m i, cross (x i - L) u⟫ = 0 ∧ 0 < ⟪m i, A - L⟫)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ i : ι, ⟪m i, negDepthVel u w L A ε (x i)⟫ ≤ 0) :
    min 0 ⟪u, X - B⟫ ≤ ⟪u, A - B⟫ := by
  by_contra hlt
  push Not at hlt
  have hmax : max lo ⟪u, A - B⟫ < min 0 ⟪u, X - B⟫ := max_lt hlo hlt
  let h : ℝ := (max lo ⟪u, A - B⟫ + min 0 ⟪u, X - B⟫) / 2
  have hh1 : max lo ⟪u, A - B⟫ < h := by dsimp only [h]; linarith
  have hh2 : h < min 0 ⟪u, X - B⟫ := by dsimp only [h]; linarith
  obtain ⟨L, x, m, hmu, hrow, hfail⟩ := hclosed h hh1 hh2
  obtain ⟨ε₀, hε₀, hall⟩ := exists_eps_pos_neg_depth_family u w L A x m hmu hrow
  obtain ⟨i, hi⟩ := hfail (ε₀ / 2) (by linarith)
  linarith [hall i (ε₀ / 2) (by linarith) (by linarith)]

/-- **Hook-up to `SlidingSides.freeAt_of_outline` and `FreeCorners` (Task 39):**
If a reduced outline `r : ZMod k → ℝ³` (whose vertices `W` lie in `convexHull ℝ V`
and cover every shadow fiber of `V` along `u` — allowing an interior lift `L`
on edge `EF`) satisfies the three-case `negDepthVel` sign condition at every
side endpoint, then `FreeAt W u` and hence `IsLocallyRupert V` hold. -/
theorem negDepth_isLocallyRupert_of_outline
    {V W : Finset ℝ³} {k : ℕ} [NeZero k]
    {r : ZMod k → ℝ³} {u w L A : ℝ³} {i j : ZMod k}
    (hWV : (W : Set ℝ³) ⊆ convexHull ℝ (V : Set ℝ³))
    (hsh : ∀ v ∈ V, ∃ s : ℝ, v + s • u ∈ convexHull ℝ (W : Set ℝ³))
    (hr : ∀ q, r q ∈ W)
    (hs : ∀ q, IsStrictSide W (r q) (r (q + 1)) u)
    (hK : det3 (r (i + 1) - r i) (r (j + 1) - r j) u ≠ 0)
    (m : ZMod k → ℝ³)
    (hmu : ∀ q, ⟪m q, u⟫ = 0)
    (horient : ∀ q (v : ℝ³), det3 (r (q + 1) - r q) v u = ⟪m q, v⟫)
    (hrow : ∀ q (p : Bool),
      let x := if p then r (q + 1) else r q
      0 < ⟪u, x - L⟫ * ⟪m q, w⟫ ∨
      (⟪u, x - L⟫ * ⟪m q, w⟫ = 0 ∧ 0 < ⟪m q, cross (x - L) u⟫) ∨
      (⟪u, x - L⟫ * ⟪m q, w⟫ = 0 ∧ ⟪m q, cross (x - L) u⟫ = 0 ∧ 0 < ⟪m q, A - L⟫)) :
    IsLocallyRupert V := by
  classical
  let idx := ZMod k × Bool
  let x : idx → ℝ³ := fun ⟨q, p⟩ => if p then r (q + 1) else r q
  let mv : idx → ℝ³ := fun ⟨q, _⟩ => m q
  obtain ⟨ε₀, hε₀, hall⟩ := exists_eps_pos_neg_depth_family u w L A x mv
    (fun ⟨q, _⟩ => hmu q) (fun ⟨q, p⟩ => hrow q p)
  let ε := ε₀ / 2
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  have hεlt : ε < ε₀ := by dsimp only [ε]; linarith
  have hvel : ∀ y : ℝ³,
      negDepthVel u w L A ε y =
        cross (cross u w - ε • u) y + (ε ^ 2 • (A - L) - cross (cross u w - ε • u) L) := by
    intro y
    unfold negDepthVel
    have hcr : cross (cross u w - ε • u) (y - L) =
        cross (cross u w - ε • u) y - cross (cross u w - ε • u) L := by
      ext c; fin_cases c <;> simp [cross] <;> ring
    rw [hcr]; abel
  have hfree : FreeAt W u := by
    refine SlidingSides.freeAt_of_outline hr hs hK
      (ω := cross u w - ε • u)
      (τ := ε ^ 2 • (A - L) - cross (cross u w - ε • u) L) fun q => ?_
    constructor
    · rw [horient q, ← hvel]; exact hall (q, false) ε hε0 hεlt
    · rw [horient q, ← hvel]; exact hall (q, true) ε hε0 hεlt
  have hhull : convexHull ℝ (↑(V ∪ W) : Set ℝ³) = convexHull ℝ (V : Set ℝ³) := by
    rw [Finset.coe_union]
    exact Set.Subset.antisymm
      (convexHull_min (Set.union_subset (subset_convexHull ℝ _) hWV) (convex_convexHull ℝ _))
      (convexHull_mono Set.subset_union_left)
  have hWne : W.Nonempty := ⟨r 0, hr 0⟩
  have hsh' : ∀ v ∈ V ∪ W, ∃ s : ℝ, v + s • u ∈ convexHull ℝ (W : Set ℝ³) := fun v hv => by
    rcases Finset.mem_union.mp hv with h | h
    · exact hsh v h
    · exact ⟨0, by simpa using subset_convexHull ℝ (W : Set ℝ³) h⟩
  have hloc : IsLocallyRupert (V ∪ W) :=
    freeViewOfSomeVerticesIsEnough (V ∪ W) W u Finset.subset_union_right hWne hsh' hfree
  simpa only [IsLocallyRupert, ← Finset.coe_union, hhull] using hloc

/-- **Three-apex inequality recovery at `g = 0` (Task 39):**
With cyclic opposite edge vectors `u₀ + u₁ + u₂ = 0`, if all three apex
depths satisfy `0 ≤ ⟪uᵢ, p⟫`, then all three vanish identically (`⟪uᵢ, p⟫ = 0`). -/
theorem three_apex_depths_eq_zero_of_nonneg (u₀ u₁ u₂ p : ℝ³)
    (hsum : u₀ + u₁ + u₂ = 0)
    (h0 : 0 ≤ ⟪u₀, p⟫) (h1 : 0 ≤ ⟪u₁, p⟫) (h2 : 0 ≤ ⟪u₂, p⟫) :
    ⟪u₀, p⟫ = 0 ∧ ⟪u₁, p⟫ = 0 ∧ ⟪u₂, p⟫ = 0 := by
  have hz : ⟪u₀, p⟫ + ⟪u₁, p⟫ + ⟪u₂, p⟫ = 0 := by
    rw [← inner_add_left, ← inner_add_left, hsum, inner_zero_left]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Exact 12-contact sign derivation for a six-corner rim `[L, B, X, C, A, D]` (Task 39, step 1):**
Given a lift `L` on the collapsed edge `EF` (`E - L = t • u`) with depth
`⟪u, L - B⟫ = h` satisfying `⟪u, A - B⟫ < h < min 0 ⟪u, X - B⟫`,
direction `w = C - X`, and inward normals `m : ZMod 6 → ℝ³` ordered
`0: LB, 1: BX, 2: XC, 3: CA, 4: AD, 5: DL`:
every one of the 12 endpoint contacts satisfies the three-case `negDepthVel`
leading-positive condition from the rim's geometric sign conditions. -/
theorem six_corner_negDepth_row_signs
    {u w B L E X C A D : ℝ³} {t h : ℝ}
    (hw : w = C - X) (hpar : E - L = t • u)
    (hL_depth : ⟪u, L - B⟫ = h)
    (hA_lt : ⟪u, A - B⟫ < h)
    (hh_lt_0 : h < 0)
    (hh_lt_X : h < ⟪u, X - B⟫)
    (m : ZMod 6 → ℝ³)
    (hm_XC : m 2 = cross u w)
    (hw_LB : 0 < ⟪m 0, w⟫) (hw_BX : 0 < ⟪m 1, w⟫)
    (hw_CA : ⟪m 3, w⟫ < 0) (hw_AD : ⟪m 4, w⟫ < 0)
    (hA_LB : 0 < ⟪m 0, A - L⟫)
    (hA_DL : 0 < ⟪m 5, A - L⟫)
    (hc1_XCC : 0 < ⟪cross u w, cross (C - E) u⟫)
    (hc_CAC : 0 < ⟪u, C - L⟫ * ⟪m 3, w⟫ ∨
              (⟪u, C - L⟫ * ⟪m 3, w⟫ = 0 ∧ 0 < ⟪m 3, cross (C - L) u⟫) ∨
              (⟪u, C - L⟫ * ⟪m 3, w⟫ = 0 ∧ ⟪m 3, cross (C - L) u⟫ = 0 ∧ 0 < ⟪m 3, A - L⟫))
    (hc_ADD : 0 < ⟪u, D - L⟫ * ⟪m 4, w⟫ ∨
              (⟪u, D - L⟫ * ⟪m 4, w⟫ = 0 ∧ 0 < ⟪m 4, cross (D - L) u⟫) ∨
              (⟪u, D - L⟫ * ⟪m 4, w⟫ = 0 ∧ ⟪m 4, cross (D - L) u⟫ = 0 ∧ 0 < ⟪m 4, A - L⟫))
    (hc_DLD : 0 < ⟪u, D - L⟫ * ⟪m 5, w⟫ ∨
              (⟪u, D - L⟫ * ⟪m 5, w⟫ = 0 ∧ 0 < ⟪m 5, cross (D - L) u⟫) ∨
              (⟪u, D - L⟫ * ⟪m 5, w⟫ = 0 ∧ ⟪m 5, cross (D - L) u⟫ = 0 ∧ 0 < ⟪m 5, A - L⟫)) :
    let r : ZMod 6 → ℝ³ := ![L, B, X, C, A, D]
    ∀ (q : ZMod 6) (p : Bool),
      let y := if p then r (q + 1) else r q
      0 < ⟪u, y - L⟫ * ⟪m q, w⟫ ∨
      (⟪u, y - L⟫ * ⟪m q, w⟫ = 0 ∧ 0 < ⟪m q, cross (y - L) u⟫) ∨
      (⟪u, y - L⟫ * ⟪m q, w⟫ = 0 ∧ ⟪m q, cross (y - L) u⟫ = 0 ∧ 0 < ⟪m q, A - L⟫) := by
  have hzB : 0 < ⟪u, B - L⟫ := by
    have : B - L = -(L - B) := by abel
    rw [this, inner_neg_right, hL_depth]; linarith
  have hzX : 0 < ⟪u, X - L⟫ := by
    have : X - L = (X - B) - (L - B) := by abel
    rw [this, inner_sub_right, hL_depth]; linarith
  have hzA : ⟪u, A - L⟫ < 0 := by
    have : A - L = (A - B) - (L - B) := by abel
    rw [this, inner_sub_right, hL_depth]; linarith
  have hcr0 : cross (0 : ℝ³) u = 0 := by
    ext i; fin_cases i <;> simp [cross]
  have hmXC_w : ⟪m 2, w⟫ = 0 := by
    rw [hm_XC]; simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, cross]; simp; ring
  have hXC_C : 0 < ⟪m 2, cross (C - L) u⟫ := by
    rw [hm_XC, xc_C_coeff_eq hpar]; exact hc1_XCC
  have hXC_X : 0 < ⟪m 2, cross (X - L) u⟫ := by
    rw [hm_XC, xc_X_coeff_eq hw hpar]
    have hsq : 0 ≤ ‖cross u w‖ ^ 2 := sq_nonneg _
    linarith
  dsimp only
  intro q p
  fin_cases q <;> cases p
  · -- q=0 (LB), p=false (L)
    exact Or.inr (Or.inr ⟨by simp [sub_self],
      by change ⟪m 0, cross (L - L) u⟫ = 0; rw [sub_self, hcr0, inner_zero_right], hA_LB⟩)
  · -- q=0 (LB), p=true (B)
    exact Or.inl (mul_pos hzB hw_LB)
  · -- q=1 (BX), p=false (B)
    exact Or.inl (mul_pos hzB hw_BX)
  · -- q=1 (BX), p=true (X)
    exact Or.inl (mul_pos hzX hw_BX)
  · -- q=2 (XC), p=false (X)
    exact Or.inr (Or.inl ⟨mul_eq_zero_of_right _ (by exact hmXC_w), hXC_X⟩)
  · -- q=2 (XC), p=true (C)
    exact Or.inr (Or.inl ⟨mul_eq_zero_of_right _ (by exact hmXC_w), hXC_C⟩)
  · -- q=3 (CA), p=false (C)
    exact hc_CAC
  · -- q=3 (CA), p=true (A)
    exact Or.inl (mul_pos_of_neg_of_neg hzA hw_CA)
  · -- q=4 (AD), p=false (A)
    exact Or.inl (mul_pos_of_neg_of_neg hzA hw_AD)
  · -- q=4 (AD), p=true (D)
    exact hc_ADD
  · -- q=5 (DL), p=false (D)
    exact hc_DLD
  · -- q=5 (DL), p=true (L)
    exact Or.inr (Or.inr ⟨by change ⟪u, L - L⟫ * ⟪m 5, w⟫ = 0; rw [sub_self, inner_zero_right, zero_mul],
      by change ⟪m 5, cross (L - L) u⟫ = 0; rw [sub_self, hcr0, inner_zero_right], hA_DL⟩)

end MinimalityExtra.NegativeDepth
