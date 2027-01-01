module

public import MinimalityExtra.TransverseSectionEqual
public import Minimality.RobustUnimodal

@[expose] public section

/-!
# Equal prescribed depths: full-width chord criterion (Tasks 31, 20, 42)

Formalizes the exact geometric and algebraic arguments of
`7f/PROOF-ROUNDS.md#equal-prescribed-depths`:

For a strict convex polygon with two exceptional corners `A, B` at the same
prescribed depth `z₀` and strict slack in the other corner fibers:

1. `slab_obstruction`: If `0 ≤ (X - A) · (B - A) ≤ |B - A|²` for every corner
   `X`, then the lines through `A` and `B` perpendicular to `B - A` support
   the polygon, and no rigid velocity can simultaneously move the equal-depth
   lifts of `A` strictly toward `B` and `B` strictly toward `A`.
2. `slab_fails_gives_free_support`: If some corner `X` violates
   `0 ≤ (X - A) · (B - A) ≤ |B - A|²`, then in coordinates where `A = (xA, 0)`,
   `B = (xB, 0)`, `xA < xB`, either `X.1 < xA` (so every minimum-`x` corner is
   distinct from both `A` and `B`) or `xB < X.1` (so every maximum-`x` corner
   is distinct from both `A` and `B`).
3. `no_alternating_affine_diagonals`: If two open diagonals
   `(1 - s) • p₀ + s • p₂ = (1 - t) • p₁ + t • p₃` (`s, t ∈ (0, 1)`) cross,
   then an affine height `z(p) = h + g * p.2` cannot satisfy
   `max (z p₀) (z p₂) < min (z p₁) (z p₃)` (nor the reversed inequality).
   This proves the no-alternating-peaks clause of `IsRobustUnimodal`!
4. `whole_support_gap_preserved`: When every vertex depth shifts by a value
   in `[-ε, 0]`, any interpolated depth on a segment shifts by a value in
   `[-ε, 0]`, so any pair with original depth gap `|z₁ - z₂| > ε` keeps a
   strictly nonzero depth gap `z'₁ ≠ z'₂`.
5. `exists_eps_for_whole_support`: Given finitely many positive gaps and
   finitely many strict height differences `z i < z j`, there exists `ε > 0`
   strictly smaller than every gap and preserving every strict comparison
   when any subset of heights is lowered by `ε`.
-/

open scoped RealInnerProductSpace
open Minimality
open MinimalityExtra.TransverseSectionEqual

namespace MinimalityExtra.EqualPrescribedDepths

/-- **Slab obstruction (`PROOF-ROUNDS.md#equal-prescribed-depths`):**
At equal depth `z`, for any rigid motion `(ω, τ)` and any two points
`A = (xA, yA, z)` and `B = (xB, yB, z)`, no rigid motion can satisfy both
`0 < v(A) · (B - A)` and `v(B) · (B - A) < 0`. -/
theorem slab_obstruction (ω τ : ℝ³) (xA yA xB yB z : ℝ) :
    let A : ℝ³ := WithLp.toLp 2 ![xA, yA, z]
    let B : ℝ³ := WithLp.toLp 2 ![xB, yB, z]
    let vA := cross ω A + τ
    let vB := cross ω B + τ
    let dx := xB - xA
    let dy := yB - yA
    ¬ (0 < vA 0 * dx + vA 1 * dy ∧ vB 0 * dx + vB 1 * dy < 0) := by
  dsimp only
  rintro ⟨hA, hB⟩
  have heq := equal_depth_blocks_opposite_along_chord ω τ xA yA xB yB z
  dsimp only at heq
  linarith

/-- **Slab failure yields an entire free extreme `x`-support:**
If `A = (xA, 0)`, `B = (xB, 0)` with `xA < xB`, and some corner `X` fails
`0 ≤ (X.1 - xA) * (xB - xA) ≤ (xB - xA)²`, then either:
- `min x < xA` (every minimizer of `x` is neither `A` nor `B`), or
- `xB < max x` (every maximizer of `x` is neither `A` nor `B`). -/
theorem slab_fails_gives_free_support {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι → ℝ) {iA iB iX : ι}
    (hAB : x iA < x iB)
    (hfail : ¬ (0 ≤ (x iX - x iA) * (x iB - x iA) ∧
                (x iX - x iA) * (x iB - x iA) ≤ (x iB - x iA) ^ 2)) :
    (∀ i : ι, (∀ j : ι, x i ≤ x j) → i ≠ iA ∧ i ≠ iB) ∨
    (∀ i : ι, (∀ j : ι, x j ≤ x i) → i ≠ iA ∧ i ≠ iB) := by
  have hd : 0 < x iB - x iA := sub_pos.mpr hAB
  by_cases hlt : (x iX - x iA) * (x iB - x iA) < 0
  · left
    have hX_lt : x iX < x iA := by nlinarith
    intro i hi
    have hle : x i ≤ x iX := hi iX
    exact ⟨fun h => by subst h; linarith, fun h => by subst h; linarith⟩
  · right
    push Not at hlt
    have hgt : (x iB - x iA) ^ 2 < (x iX - x iA) * (x iB - x iA) := by
      by_contra hle; push Not at hle; exact hfail ⟨hlt, hle⟩
    have hX_gt : x iB < x iX := by nlinarith
    intro i hi
    have hle : x iX ≤ x i := hi iX
    exact ⟨fun h => by subst h; linarith, fun h => by subst h; linarith⟩

/-- **No alternating peaks across crossing diagonals:**
If `(1 - s) * y₀ + s * y₂ = (1 - t) * y₁ + t * y₃` with `s, t ∈ (0, 1)`,
then the affine heights `z i = h + g * y i` cannot strictly alternate
(`max (z 0) (z 2) < min (z 1) (z 3)`). -/
theorem no_alternating_affine_diagonals
    {h g y₀ y₁ y₂ y₃ s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hcross : (1 - s) * y₀ + s * y₂ = (1 - t) * y₁ + t * y₃) :
    ¬ (max (h + g * y₀) (h + g * y₂) < min (h + g * y₁) (h + g * y₃)) := by
  intro hlt
  have h01 : h + g * y₀ < h + g * y₁ :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hlt (min_le_left _ _))
  have h03 : h + g * y₀ < h + g * y₃ :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hlt (min_le_right _ _))
  have h21 : h + g * y₂ < h + g * y₁ :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hlt (min_le_left _ _))
  have h23 : h + g * y₂ < h + g * y₃ :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hlt (min_le_right _ _))
  have heq : (1 - s) * (h + g * y₀) + s * (h + g * y₂) =
             (1 - t) * (h + g * y₁) + t * (h + g * y₃) := by
    linear_combination g * hcross
  have hmax : (1 - s) * (h + g * y₀) + s * (h + g * y₂) ≤
      max (h + g * y₀) (h + g * y₂) := by
    nlinarith [le_max_left (h + g * y₀) (h + g * y₂),
               le_max_right (h + g * y₀) (h + g * y₂)]
  have hmin : min (h + g * y₁) (h + g * y₃) ≤
      (1 - t) * (h + g * y₁) + t * (h + g * y₃) := by
    nlinarith [min_le_left (h + g * y₁) (h + g * y₃),
               min_le_right (h + g * y₁) (h + g * y₃)]
  linarith

/-- **Interpolated depth shift bound:**
If every vertex depth shift lies in `[-ε, 0]`, then the convex combination
shift `(1 - t) * δ₁ + t * δ₂` (`t ∈ [0, 1]`) lies in `[-ε, 0]`, so any pair
with original depth gap `|z₁ - z₂| > ε` keeps a strictly nonzero gap. -/
theorem whole_support_gap_preserved
    {z₁ z₂ δ₁ δ₂ ε : ℝ}
    (hδ₁ : -ε ≤ δ₁ ∧ δ₁ ≤ 0) (hδ₂ : -ε ≤ δ₂ ∧ δ₂ ≤ 0)
    (hgap : ε < |z₁ - z₂|) :
    z₁ + δ₁ ≠ z₂ + δ₂ := by
  intro heq
  have hdiff : z₁ - z₂ = δ₂ - δ₁ := by linarith
  have habs : |δ₂ - δ₁| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hdiff] at hgap
  linarith

/-- **Choice of common small `ε > 0` for whole-support lowering:**
Given finitely many strictly positive depth gaps `gap : κ → ℝ` and finitely
many strict height comparisons `z i < z j` (indexed by `ι`), there exists
`ε > 0` strictly below every gap and preserving every strict comparison when
each height shifts by any value in `[-ε, 0]`. -/
theorem exists_eps_for_whole_support
    {κ ι : Type*} [Fintype κ] [Fintype ι]
    (gap : κ → ℝ) (hgap : ∀ k, 0 < gap k)
    (z : ι → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ k : κ, ε < gap k) ∧
      (∀ (i j : ι) (δi δj : ℝ), z i < z j →
        -ε ≤ δi → δi ≤ 0 → -ε ≤ δj → δj ≤ 0 → z i + δi < z j + δj) := by
  classical
  let sGap : Finset ℝ := Finset.univ.image gap
  let sPair : Finset ℝ :=
    (Finset.univ.product Finset.univ).filter (fun p : ι × ι => z p.1 < z p.2)
      |>.image (fun p => z p.2 - z p.1)
  let sAll : Finset ℝ := insert 1 (sGap ∪ sPair)
  have hsNe : sAll.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
  let m : ℝ := sAll.min' hsNe
  have hm_pos : 0 < m := by
    have hm_mem : m ∈ sAll := Finset.min'_mem sAll hsNe
    simp only [sAll, Finset.mem_insert, Finset.mem_union] at hm_mem
    rcases hm_mem with h1 | hg | hp
    · rw [h1]; norm_num
    · simp only [sGap, Finset.mem_image, Finset.mem_univ, true_and] at hg
      obtain ⟨k, hk⟩ := hg; rw [← hk]; exact hgap k
    · simp only [sPair, Finset.mem_image, Finset.mem_filter] at hp
      obtain ⟨⟨i, j⟩, ⟨_, hij⟩, heq⟩ := hp; rw [← heq]; linarith
  refine ⟨m / 2, by linarith, ?_, ?_⟩
  · intro k
    have hle : m ≤ gap k := Finset.min'_le sAll (gap k) (by
      simp [sAll, sGap])
    linarith
  · intro i j δi δj hij hδi0 hδi1 hδj0 hδj1
    have hle : m ≤ z j - z i := Finset.min'_le sAll (z j - z i) (by
      simp only [sAll, Finset.mem_insert, Finset.mem_union, sPair,
        Finset.mem_image, Finset.mem_filter]
      right; right; exact ⟨(i, j), ⟨by simp, hij⟩, rfl⟩)
    linarith

end MinimalityExtra.EqualPrescribedDepths
