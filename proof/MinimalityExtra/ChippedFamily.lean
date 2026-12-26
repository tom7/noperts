module

public import ChippedM18.ModelData
public import MinimalityExtra.ThreefoldNear
public import MinimalityExtra.HubEdge

/-!
# A family of solids through the Chipped M18

Put the apex at `0`, and let `p₀`, `p₁`, `p₂` be unit vectors along the three edges at the apex, with `⟪pᵢ, pⱼ⟫ = g` for `i ≠ j`. The point with
the coordinates `(X, Y, H)` is `X p₀ + Y p₁ + H p₂`. The planes of the solid are, up to the permutations of the coordinates:

* the planes of the apex, `H = 0`;
* the plane through `p₀`, `p₁` and `(x, x, z)`;
* the plane through `(1 + τ) p₀`, `(x, z, x)` and `(x, x, z)`;
* the plane of a chip, `X + ν (Y + H) = N`;
* the plane through `(x, x, z)`, `(x, z, x)` and `(z, x, x)`.

`chippedFamily` lists the 19 vertices. For `g = 0`, `x = 64/81`, `z = 22/81`, `τ = 0`, `ν = 1/7`, `N = 53/54` this is the Chipped M18, scaled by
`32/27` and moved (`chippedFamily_published`).
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix
open ThreefoldNear ArcCap MinimalityExtra.HubEdge

namespace MinimalityExtra

/-- Unit vectors with the product `g` for any two of them. For `g = 0` they are `(-1, 2, 2) / 3`, `(2, -1, 2) / 3` and `(2, 2, -1) / 3`. -/
noncomputable def chippedEdge (g : ℝ) (k : Fin 3) : ℝ³ :=
  ((√(1 + 2 * g) + √(1 - g)) / 3) • !₂[1, 1, 1] - √(1 - g) • EuclideanSpace.single k 1

/-- The vertex of a chip on an edge of the face `p₀ p₁` has the coordinates `(1 - Y, Y, 0)` with this `Y`. -/
noncomputable def chipY (ν N : ℝ) : ℝ := (1 - N) / (1 - ν)
/-- The sum `Y + H` for the third kind of vertex of a chip. -/
noncomputable def chipS (x z τ ν N : ℝ) : ℝ := (x + z) * (1 + τ - N) / (1 + τ - x - (x + z) * ν)
/-- The coordinate `H` for the third kind of vertex of a chip. -/
noncomputable def chipH (x z τ ν N : ℝ) : ℝ := z * (N - ν * chipS x z τ ν N + chipS x z τ ν N - 1) / (z - 1 + 2 * x)

/-- The coordinates of the 19 vertices, in the order of `ChippedM18.vertexQ`. Here `y = chipY ν N`, `h = chipH ..`, `s = chipS ..`. -/
noncomputable def chippedCoord (x z τ ν N : ℝ) : Fin 19 → ℝ × ℝ × ℝ :=
  let y := chipY ν N
  let s := chipS x z τ ν N
  let h := chipH x z τ ν N
  let a := N - ν * s
  ![(N, 0, 0), (1 - y, y, 0), (1 - y, 0, y), (a, s - h, h), (a, h, s - h), (0, 0, 0), (x, x, z), (x, z, x), (s - h, a, h), (s - h, h, a),
    (y, 1 - y, 0), (y, 0, 1 - y), (0, N, 0), (0, 0, N), (0, 1 - y, y), (0, y, 1 - y), (h, a, s - h), (h, s - h, a), (z, x, x)]

/-- The point with the coordinates `c` for the edges `p`. -/
def atEdges (p : Fin 3 → ℝ³) (c : ℝ × ℝ × ℝ) : ℝ³ := c.1 • p 0 + c.2.1 • p 1 + c.2.2 • p 2

/-- The solids of the family. -/
noncomputable def chippedFamily (g x z τ ν N : ℝ) (i : Fin 19) : ℝ³ := atEdges (chippedEdge g) (chippedCoord x z τ ν N i)

theorem chipY_published : chipY (1 / 7) (53 / 54) = 7 / 324 := by norm_num [chipY]
theorem chipS_published : chipS (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54) = 301 / 891 := by norm_num [chipS]
theorem chipH_published : chipH (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54) = 7 / 81 := by rw [chipH, chipS_published]; norm_num

/-- **At the published values the solid is the Chipped M18**, up to the scale `27/32` and a translation. -/
theorem chippedFamily_published (i : Fin 19) :
    (!₂[(ChippedM18.vertexQ i 0 : ℝ), ChippedM18.vertexQ i 1, ChippedM18.vertexQ i 2] : ℝ³) = !₂[-9 / 32, -9 / 32, -9 / 32] +
      (27 / 32 : ℝ) • chippedFamily 0 (64 / 81) (22 / 81) 0 (1 / 7) (53 / 54) i := by
  simp only [chippedFamily, chippedCoord, chipY_published, chipS_published, chipH_published]
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [ChippedM18.vertexQ, atEdges, chippedEdge] <;> norm_num

theorem sym_chippedEdge {g : ℝ} (h0 : -(1 / 2) ≤ g) (h1 : g ≤ 1) : ThreefoldNear.Sym g (chippedEdge g) := by
  have e1 := Real.sq_sqrt (by linarith : 0 ≤ 1 + 2 * g)
  have e2 := Real.sq_sqrt (by linarith : 0 ≤ 1 - g)
  intro i j
  rw [inner3]
  fin_cases i <;> fin_cases j <;> simp [chippedEdge] <;> first | linear_combination e1 / 3 + 2 * e2 / 3 | linear_combination e1 / 3 - e2 / 3
end MinimalityExtra
