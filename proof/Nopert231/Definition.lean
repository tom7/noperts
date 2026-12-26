module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Nopert #231

Nopert #231 has 20 vertices and 27 faces: a pentagon at the top and one at the bottom, five quadrilaterals and twenty
triangles. If you turn it around the `z`-axis by 72 degrees, it stays the same. So four of its vertices, the seeds,
are enough: the others are their images when they are turned once, twice, three and four times. The cosine and the sine
of 72 degrees are irrational, so these images have irrational coordinates.

The seeds were found by Tom's optimizer (`search/nopert231`). Then the solid was made a little smaller, and its vertices
were rounded to rational points. To make the quadrilaterals planar, the vertices that come from seed 1 were moved into the
planes of the other three corners. That is why seed 1 has such long fractions.

But these planes went through rounded points. If the rational seeds are turned exactly, the corners of a quadrilateral are
only nearly in one plane. So in #231 the height of seed 1 isn't the one in the table, but `z1`: this is the height that
puts seed 1 exactly into the plane through seed 2, seed 3, and seed 2 turned back by 72 degrees. The two heights
differ by less than `10⁻¹⁵`.
-/

open Real

namespace Nopert231

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The rational seeds. Seed 0 is a corner of the pentagon at the top, and seed 3 of the one at the bottom. -/
def seedVertex : Fin 4 → Fin 3 → ℚ := ![
  ![95607336653427/2251799813685248, 2553994589029803/4503599627370496, 2543749016773927/4503599627370496],
  ![-208438279230124513419938539900593729786333151670672382452695213771090003193121/1224076267873291663352087115250153476427671495980998537313412680646657006632960, 57448722305781971304474826913106443457274909479993890866304180896460827989341/61203813393664583167604355762507673821383574799049926865670634032332850331648, 367115662294595894988744286384259356731936051817244634113235267091647325950663/1224076267873291663352087115250153476427671495980998537313412680646657006632960],
  ![-1259122882292673/4503599627370496, 1003756700517363/1125899906842624, -189740010677929/4503599627370496],
  ![129357367826243/2251799813685248, 1354183983942773/2251799813685248, -1718020733186383/2251799813685248]
]

/-- The point `p`, turned `k` times by 72 degrees around the `z`-axis. -/
noncomputable def turn (k : Fin 5) (p : ℝ³) : ℝ³ :=
  WithLp.toLp 2 ![cos (2 * π * k / 5) * p 0 - sin (2 * π * k / 5) * p 1, sin (2 * π * k / 5) * p 0 + cos (2 * π * k / 5) * p 1, p 2]

/-- The 20 vertices of the solid with the seeds `s`. -/
noncomputable def verts (s : Fin 4 → ℝ³) : Finset ℝ³ :=
  Finset.univ.image fun i : Fin 5 × Fin 4 => turn i.1 (s i.2)

/-- The height of seed 1. The vector `(dx, dy, 0)` goes from seed 2 to the same seed turned back by 72 degrees, and
`(ex, ey, ez)` goes from seed 2 to seed 3. Their cross product `(nx, ny, nz)` is orthogonal to the plane. -/
noncomputable def z1 : ℝ :=
  let x (j : Fin 4) : ℝ := seedVertex j 0
  let y (j : Fin 4) : ℝ := seedVertex j 1
  let z (j : Fin 4) : ℝ := seedVertex j 2
  let dx := (cos (2 * π / 5) - 1) * x 2 + sin (2 * π / 5) * y 2
  let dy := -sin (2 * π / 5) * x 2 + (cos (2 * π / 5) - 1) * y 2
  let ex := x 3 - x 2
  let ey := y 3 - y 2
  let ez := z 3 - z 2
  let nx := -ez * dy
  let ny := ez * dx
  let nz := ex * dy - ey * dx
  z 2 - (nx * (x 1 - x 2) + ny * (y 1 - y 2)) / nz

/-- The seeds of #231: those in the table, but seed 1 has the height `z1`. -/
noncomputable def seed (j : Fin 4) : ℝ³ :=
  WithLp.toLp 2 ![seedVertex j 0, seedVertex j 1, if j = 1 then z1 else seedVertex j 2]

/-- **Nopert #231.** -/
noncomputable def nopert231 : Finset ℝ³ := verts seed

end Nopert231

end
