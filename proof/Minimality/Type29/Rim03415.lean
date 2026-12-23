module

public import MathlibSubset
public import Minimality.Type29.Edge34
public import Minimality.Type29.RimCert12

/-!
# Type 29: a total order on the rim 03415, inside the plane of the facet 346

The view `v = U + w B`, `U = x3 - x6`, `B = x4 - x6`, lies strictly inside a side of the cone of the rim 03415 (it is not the common direction of two facets).
There `y5 < y0 < y3 < y4 < y1`, so this rim cannot fail (`chain_false`).  The rows used, with `C = x5 - x6`, `S = s + t - 1`, `P = x3 - x4 = U - B`:

* `R34`: the row 3, 4 of the rim 0143 at `U + w1 B`;  `R14`: the row 1, 4 of the same rim at `U + w0 B`;
* the two cases at the edge 34 (`cases34`).  Case A dies by `R34` alone: `(h S w1 - F08) (|B|² - ⟪U, B⟫) ≤ 0`.  Case B gives `y3 < y4` for `w S (k - h) > F28 - F08`.
* `y4 < y1` from `R14` and case B;  `y5 < y0` and `y0 < y3` from `R34` and `R14`, with the free weights `n1`, `n2`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts

namespace Minimality.H29.Rim03415
open Minimality.H29.Edge34 Minimality.H29.RimCerts12

section geom
variable {x : Fin 7 → ℝ³}

/-- The vectors used, in terms of `x3 - x6`, `x4 - x6`, `x5 - x6`. -/
theorem frame (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) :
    (s + t - 1) • (x 0 - x 5) = (h * (s + t - 1)) • (x 3 - x 6) + ((1 - t) * a - s * b - s * h + s) • (x 4 - x 6) + ((t * a + (s - 1) * b - t * h + t) - (s + t - 1)) • (x 5 - x 6) ∧
    (s + t - 1) • (x 3 - x 0) = ((1 - h) * (s + t - 1)) • (x 3 - x 6) + (-((1 - t) * a - s * b - s * h + s)) • (x 4 - x 6) + (-(t * a + (s - 1) * b - t * h + t)) • (x 5 - x 6) ∧
    (s + t - 1) • (x 1 - x 4) = (1 - t) • (x 4 - x 6) + t • (x 5 - x 6) ∧
    ∀ w, Y N (s + w * (s - 1)) (t + w * t) (-1) = (x 3 - x 6) + w • (x 4 - x 6) := by
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h0 : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by simpa [rimCpt] using coord N L 0
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h36, h46, h56, show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, h0]; module
  · rw [h36, h46, h56, show x 3 - x 0 = (x 3 - x 1) - (x 0 - x 1) by abel, h0]; module
  · rw [h46, h56, show x 1 - x 4 = -(x 4 - x 1) by abel]; module
  · intro w; rw [h36, h46]; unfold Y; module

end geom

end Minimality.H29.Rim03415
