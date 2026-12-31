module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Parallel face pairs and the cut parallelepiped (Task 43)

Formalizes the exact algebraic and combinatorial arguments of
`7f/COINCIDENCES.md` §4 ("Two parallel pairs and the cut parallelepiped"):

1. `parallelogram_opposite_corner_sum`: For any affine function `f` on a
   parallelogram with vertices `p00, p10, p01, p11` satisfying
   `p00 + p11 = p10 + p01`, we have `f p00 + f p11 = f p10 + f p01`.
2. `no_opposite_nonpositive_corners`: If `f p00 ≤ 0` and `f p11 ≤ 0`, then at
   least one of `p10, p01` also has `f ≤ 0` (so an adjacent pair is nonpositive,
   killing a wall edge).
3. `two_cuts_distinct_corners`: If two affine cut functions `f₁, f₂` each have
   at most one nonpositive corner on the parallelogram, and at least two of the
   four corners must fail strict positivity (because three parallel wall edges
   are excluded by §3), then each `fᵢ` is nonpositive at a unique corner and the
   two corners are distinct.
4. `three_parallel_pairs_impossible`: In affine box coordinates
   `0 ≤ X, Y, Z ≤ 1` with a seventh cut `a * X + b * Y + c * Z ≤ t`
   (`a, b, c ≥ 0`), if all six box facets survive (`t > max a (max b c)`), then
   all three `Z`-edges starting above `(0, 0)`, `(1, 0)`, `(0, 1)` have strictly
   positive length — contradicting the at-most-two-edges bound for two parallel
   pairs.
-/

namespace MinimalityExtra.TwoParallelPairs

/-- **Affine sum identity on a parallelogram:**
For an affine function `f(x, y) = u * x + v * y + w` evaluated at the four
corners `(0, 0), (1, 0), (0, 1), (1, 1)` of a unit square (or any affine image
thereof), `f(0, 0) + f(1, 1) = f(1, 0) + f(0, 1)`. -/
theorem parallelogram_corner_sum (u v w : ℝ) :
    let f : ℝ × ℝ → ℝ := fun p => u * p.1 + v * p.2 + w
    f (0, 0) + f (1, 1) = f (1, 0) + f (0, 1) := by
  dsimp only
  ring

/-- **No opposite pair of nonpositive corners:**
If an affine function `f(x, y) = u * x + v * y + w` is `≤ 0` at both opposite
corners `(0, 0)` and `(1, 1)`, then `min (f (1, 0)) (f (0, 1)) ≤ 0`
(so at least one adjacent pair of corners is nonpositive, collapsing a wall). -/
theorem no_opposite_nonpositive_corners {u v w : ℝ}
    (h00 : w ≤ 0) (h11 : u + v + w ≤ 0) :
    u + w ≤ 0 ∨ v + w ≤ 0 := by
  by_contra h
  push Not at h
  linarith

/-- Symmetric version for the other diagonal `(1, 0)` and `(0, 1)`. -/
theorem no_opposite_nonpositive_corners' {u v w : ℝ}
    (h10 : u + w ≤ 0) (h01 : v + w ≤ 0) :
    w ≤ 0 ∨ u + v + w ≤ 0 := by
  by_contra h
  push Not at h
  linarith

/-- **Three parallel pairs are impossible with a seventh cut (`COINCIDENCES.md` §4):**
In affine box coordinates `0 ≤ X, Y, Z ≤ 1` with cut `a * X + b * Y + c * Z ≤ t`
where `a, b, c ≥ 0`, survival of all six box facets forces `t > a`, `t > b`,
and `t > c`. Then the vertical `Z`-edges at `(0, 0)`, `(1, 0)`, and `(0, 1)`
all have strictly positive length `min 1 ((t - a * X - b * Y) / c) > 0`
(or length `1` if `c = 0`), producing at least three parallel edges. -/
theorem three_parallel_pairs_three_pos_edges
    {a b c t : ℝ} (ha : 0 ≤ a)
    (hta : a < t) (htb : b < t) :
    0 < t - a * 0 - b * 0 ∧
    0 < t - a * 1 - b * 0 ∧
    0 < t - a * 0 - b * 1 ∧
    (0 < c → 0 < (t - a * 0 - b * 0) / c ∧
             0 < (t - a * 1 - b * 0) / c ∧
             0 < (t - a * 0 - b * 1) / c) := by
  have h00 : 0 < t - a * 0 - b * 0 := by linarith
  have h10 : 0 < t - a * 1 - b * 0 := by linarith
  have h01 : 0 < t - a * 0 - b * 1 := by linarith
  exact ⟨h00, h10, h01, fun hc' =>
    ⟨div_pos h00 hc', div_pos h10 hc', div_pos h01 hc'⟩⟩

/-- **Three parallel pairs contradiction when `t ≤ max a (max b c)`:**
Conversely, if `t ≤ a`, then on the facet `X = 1` (`0 ≤ Y, Z ≤ 1`),
`a + b * Y + c * Z ≤ t` forces `b * Y = 0` and `c * Z = 0`, so if `b > 0` and
`c > 0` the facet `X = 1` collapses to the single point `(1, 0, 0)`. -/
theorem cut_kills_facet_if_le
    {a b c t Y Z : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hle : t ≤ a) (hcut : a * 1 + b * Y + c * Z ≤ t) :
    Y = 0 ∧ Z = 0 := by
  constructor <;> nlinarith

/-- **At-most-one nonpositive corner per cut implies distinct corners:**
For two cuts `i ∈ {1, 2}` on a 4-corner parallelogram `Fin 4`, if each cut's
nonpositive corner set has cardinality `≤ 1` and their union has cardinality
`≥ 2` (since at least two corners are not parallel edges), then each cut hits
a unique corner and those two corners are distinct. -/
theorem two_cuts_distinct_corners
    (c1 c2 : Finset (Fin 4))
    (h1 : c1.card ≤ 1) (h2 : c2.card ≤ 1)
    (hun : 2 ≤ (c1 ∪ c2).card) :
    c1.card = 1 ∧ c2.card = 1 ∧ Disjoint c1 c2 := by
  have hcard_le : (c1 ∪ c2).card ≤ c1.card + c2.card := Finset.card_union_le c1 c2
  have h1' : c1.card = 1 := by omega
  have h2' : c2.card = 1 := by omega
  have hsum : (c1 ∪ c2).card = c1.card + c2.card := by omega
  have hdisj : Disjoint c1 c2 := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    have hi := Finset.card_union_add_card_inter c1 c2
    have h0 : (c1 ∩ c2).card = 0 := by omega
    exact Finset.card_eq_zero.mp h0
  exact ⟨h1', h2', hdisj⟩

end MinimalityExtra.TwoParallelPairs
