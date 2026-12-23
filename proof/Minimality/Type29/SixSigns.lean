module

public import Minimality.Type29NF

/-!
# Type 29: six sign patterns

Four determinants of facet normals decide the rays of the rim 0143: `D1 = [015, 035, 234] / a`, `D2 = [015, 023, 234]`, `D3 = [015, 023, 346]`, `D4 = [015, 035, 346] / a`.
In convex position with `h < a` and `k ≤ 1 + c` the positive ones satisfy `D4 ⇒ D1`, `D4 ⇒ D3`, `D1 ⇒ D2`, `D3 ⇒ D2`: six patterns out of sixteen, ties included.
So a case split by these signs is exhaustive.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.H29.SixSigns

/-- `[015, 035, 234] / a`. -/
def D1 (a b h c e k : ℝ) : ℝ := (1 - b) * (1 + c - k) - (a - h) * e
/-- `[015, 035, 346] / a`. -/
def D4 (a b h s t : ℝ) : ℝ := (1 - b) * (s - 1) - (a - h) * t
/-- `[015, 023, 234]`. -/
def D2 (a b h c e k : ℝ) : ℝ :=
  (1 + c - k) * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + (a - h) * e * (a * (1 - k) - c * (1 - h))
/-- `[015, 023, 346]`. -/
def D3 (a b h c e k s t : ℝ) : ℝ :=
  (s - 1) * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + (a - h) * t * (a * (1 - k) - c * (1 - h))

/-- The hypotheses: letters positive, `h < a`, `k ≤ 1 + c`, and three facets have the remaining vertices on one side. -/
structure Hyp (a b h c e k s t : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  he : 0 < e
  ht : 0 < t
  hst : 1 < s + t
  hL : h < a
  hg : k ≤ 1 + c
  /-- vertex 4 and the facet 035 -/
  h4 : 0 < 1 - b - h + a
  /-- vertex 2 and the facet 035 -/
  h2 : 0 < a * e + a * (1 - k) - c * (1 - b - h)
  /-- vertex 2 and the facet 346 -/
  h6 : 0 < t * (1 + c - k) - (s - 1) * e

variable {a b h c e k s t : ℝ}

/-- The hypotheses are satisfiable (a shape of the pool). -/
example : Hyp 1 (7/8) (1/8) 7 1 (15/8) (7/2) (3/4) := by constructor <;> norm_num

end Minimality.H29.SixSigns
