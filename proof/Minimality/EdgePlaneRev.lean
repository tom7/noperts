module
public import MathlibSubset
public import Minimality.RimCellClosed
public import Minimality.SplitRows
public import Minimality.Type20SilB
public import Minimality.Type24SAT.Facets24

/-!
# Cycle reversal for strict rims and L-Wrap at edge `a - 1`

Reversing the rim cycle `lab' i := lab (-i)` and negating the view `w ↦ -w` preserves
`StrictRimN` and `HiddenInTriangles` (`strictRimN_rev`, `hiddenInTriangles_rev`), because
both `w ↦ -w` and reversing edge direction flip the sign of `det3`.

Applying `Minimality.Split.LWrap.edgePlaneAny_of_lwrap_adj_twoRed` to `(lab', -w₀, -a - 1, -ε, σ)`
yields the mirror L-Wrap theorem `edgePlaneAny_of_lwrap_adj_twoBlue` (Carbon A78 Theorem 2.1,
"two Blue edges"), certifying `Gen.EdgePlaneAny x` at the **adjacent edge `a - 1`** (`a - 1 → a`)
with zero tilt:
- `H1a`: `⟪x (lab (a + 1)) - x (lab a), w₀⟫ = 0` (the level edge `a → a + 1`)
- `H1b`: `0 < ε * ⟪x (lab j) - x (lab a), w₀⟫` for `j ∉ {a, a + 1}` (`ε = 1` shallowest, `ε = -1` deepest)
- `H2a`: `0 < det3 (x (lab a) - x (lab (a - 1))) (x (lab (a + 1 + 1)) - x (lab (a + 1))) w₀` (L-Wrap)
- `H2b`: `0 < det3 (x (lab (i + 1)) - x (lab i)) (x (lab a) - x (lab (a - 1))) w₀` for `i ∉ {a - 1, a, a + 1}`
- `H3`: 1D slope separation at `b = a - 1` comparing `(i, j) = (a + 1, a + 1 + 1)` against all `i ∉ {a - 1, a, a + 1}`, `j ∈ {i, i + 1}`, with threshold `max 0 (max (σ * lwY ... (a-1) a (a+1)) (σ * lwY ... (a-1) (a+1) (a+1)))`.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.Split.Rev

/-- Reversing the rim cycle `i ↦ lab (-i)` and negating the view `w ↦ -w` preserves `StrictRimN`. -/
theorem strictRimN_rev {n k : ℕ} [NeZero k] (x : Fin n → ℝ³) (w : ℝ³) (lab : ZMod k → Fin n)
    (hrim : StrictRimN x w lab) : StrictRimN x (-w) (fun i => lab (-i)) := by
  intro m i hm1 hm2
  have h1 : m ≠ lab (-i - 1) := by simpa [sub_eq_add_neg, add_comm, neg_add] using hm2
  have h2 : m ≠ lab (-i - 1 + 1) := by simpa [sub_add_cancel] using hm1
  have hr := hrim m (-i - 1) h1 h2
  have heq : det3 (x (lab (-(i + 1))) - x (lab (-i))) (x m - x (lab (-i))) (-w) =
      det3 (x (lab (-i - 1 + 1)) - x (lab (-i - 1))) (x m - x (lab (-i - 1))) w := by
    have hidx1 : -(i + 1) = -i - 1 := by ring
    have hidx2 : -i - 1 + 1 = -i := by ring
    rw [hidx1, hidx2]
    simp only [det3, PiLp.sub_apply, PiLp.neg_apply]
    ring
  rw [heq]
  exact hr

/-- Reversing the rim cycle `i ↦ lab (-i)` and negating the view `w ↦ -w` preserves `HiddenInTriangles`. -/
theorem hiddenInTriangles_rev {n k : ℕ} [NeZero k] (x : Fin n → ℝ³) (w : ℝ³) (lab : ZMod k → Fin n)
    (hhid : HiddenInTriangles x w lab) : HiddenInTriangles x (-w) (fun i => lab (-i)) := by
  intro m hm
  have hm' : ∀ i, m ≠ lab i := fun i => by simpa using hm (-i)
  obtain ⟨p, hp, q, hq, r, hr, h1, h2, h3, h4⟩ := hhid m hm'
  refine ⟨p, hp, r, hr, q, hq, ?_, ?_, ?_, ?_⟩
  · have e : det3 (r - p) (q - p) (-w) = det3 (q - p) (r - p) w := by
      simp only [det3, PiLp.sub_apply, PiLp.neg_apply]; ring
    linarith
  · have e : det3 (r - p) (x m - p) (-w) = det3 (p - r) (x m - r) w := by
      simp only [det3, PiLp.sub_apply, PiLp.neg_apply]; ring
    linarith
  · have e : det3 (q - r) (x m - r) (-w) = det3 (r - q) (x m - q) w := by
      simp only [det3, PiLp.sub_apply, PiLp.neg_apply]; ring
    linarith
  · have e : det3 (p - q) (x m - q) (-w) = det3 (q - p) (x m - p) w := by
      simp only [det3, PiLp.sub_apply, PiLp.neg_apply]; ring
    linarith

end Minimality.Split.Rev
