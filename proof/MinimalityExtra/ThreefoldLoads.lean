module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Forces for the views of a solid with a three-fold axis: the statement

The solid has the vertices `p₀, p₁, p₂`, `z pᵢ + x pⱼ + x pₖ` and `0`, where the `pᵢ` are unit vectors and any two of them have the product `g`. Points and
views are written by their coefficients in the basis `p₀, p₁, p₂` (`vt`), and forces by their products with `p₀, p₁, p₂`. Nothing here depends on the choice of the `pᵢ`.

* `Loaded x z g u`: at the view `u` there are forces in balance, each strictly inward for one vertex, at vertices that do not lie in a plane.
* `InT0 x z g`, `InT1 x z g`: the parameters lie in the interior of a certain tetrahedron. Two faces of the second one lie in the planes `g = 0` (right angles at the
  apex) and `x - z = 1 / 2` (the triangle of the three other vertices is half as large as that of the `pᵢ`).
* `Systems G x z`: the property `G` holds on 55 open cones (12 rays, 28 plane angles, 15 cones over triangles). Together with the rays of `(1,0,0)` and
  `(1,0,-1)` they fill the cone over `(1,1,1), (2,-1,-1), (1,1,-2)`.
-/

@[expose] public section

namespace ThreefoldRigid

/-- The product of two vectors. -/
def dt (a b : Fin 3 → ℝ) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- The cross product. -/
def cr (a b : Fin 3 → ℝ) : Fin 3 → ℝ := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- A multiple of the inverse of the matrix of the products of the `pᵢ`: the matrix `(1 + 2 g) 1 - g J`, where all entries of `J` are `1`. -/
def cog (g : ℝ) (a : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => (1 + 2 * g) * a i - g * (a 0 + a 1 + a 2)

/-- The coefficients of the vertices: the three ends of the edges at the apex, the vertices opposite to them, and the apex. -/
def vt (x z : ℝ) : Fin 7 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![z, x, x], ![x, z, x], ![x, x, z], ![0, 0, 0]]

/-- **Forces at the view `u`.** The force `f i` acts at the vertex `i` of the set `I`. It is orthogonal to the view, and `i` is the only extreme vertex in its
direction. The sum of the forces and the sum of their torques vanish, and four of the vertices in `I` do not lie in a plane. -/
def Loaded (x z g : ℝ) (u : Fin 3 → ℝ) : Prop :=
  ∃ (I : Finset (Fin 7)) (f : Fin 7 → Fin 3 → ℝ), (∀ i ∈ I, dt (f i) u = 0) ∧ (∀ i ∈ I, ∀ j, j ≠ i → dt (f i) (vt x z j) < dt (f i) (vt x z i)) ∧
    ∑ i ∈ I, f i = 0 ∧ ∑ i ∈ I, cr (vt x z i) (cog g (f i)) = 0 ∧
    ∃ a ∈ I, ∃ b ∈ I, ∃ c ∈ I, ∃ d ∈ I, dt (cr (vt x z b - vt x z a) (vt x z c - vt x z a)) (vt x z d - vt x z a) ≠ 0

/-- The interior of the tetrahedron with the corners `(777, 276, -1)`, `(788, 286, -1)`, `(803, 258, -1)`, `(800, 299, -28)`, divided by `1000`. -/
def InT0 (x z g : ℝ) : Prop :=
  ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a + b + c + d = 1 ∧ 1000 * x = 777 * a + 788 * b + 803 * c + 800 * d ∧
    1000 * z = 276 * a + 286 * b + 258 * c + 299 * d ∧ 1000 * g = -a - b - c - 28 * d

/-- The interior of the tetrahedron with the corners `(7768, 2768, 0)`, `(7883, 2883, 0)`, `(8035, 2591, 0)`, `(8011, 3011, -283)`, divided by `10000`. -/
def InT1 (x z g : ℝ) : Prop :=
  ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a + b + c + d = 1 ∧ 10000 * x = 7768 * a + 7883 * b + 8035 * c + 8011 * d ∧
    10000 * z = 2768 * a + 2883 * b + 2591 * c + 3011 * d ∧ 10000 * g = -283 * d

/-- The sizes of the parameters that are used outside the calculations. -/
structure Rough (x z g : ℝ) : Prop where
  x0 : 7 / 10 < x
  x1 : x < 9 / 10
  z0 : 1 / 5 < z
  z1 : z < 2 / 5
  g0 : -(1 / 20) < g
  g1 : g < 0

/-- `G` holds on the ray of `X`. -/
def On1 (G : (Fin 3 → ℝ) → Prop) (X : Fin 3 → ℝ) : Prop := ∀ l : ℝ, 0 < l → G (l • X)
/-- `G` holds inside the plane angle of `X`, `Y`. -/
def On2 (G : (Fin 3 → ℝ) → Prop) (X Y : Fin 3 → ℝ) : Prop := ∀ l m : ℝ, 0 < l → 0 < m → G (l • X + m • Y)
/-- `G` holds inside the cone over `X`, `Y`, `Z`. -/
def On3 (G : (Fin 3 → ℝ) → Prop) (X Y Z : Fin 3 → ℝ) : Prop := ∀ l m n : ℝ, 0 < l → 0 < m → 0 < n → G (l • X + m • Y + n • Z)

/-- The property `G` holds on 55 open cones. The corners are `O (1,1,1)`, `A (1,0,0)`, `K (1,1,0)`, `N (1,0,-1)`, `Q (2,-1,-1)`, `R (1,1,-2)`, `W (14,9,0)`,
`Z (2x-1,z,0)`, `H (2x-1-z,z,z)`, `U (2x-1,2x-1,2z)`, `C (x,z,x-1)`, `B (x+z,0,x-1)`, `M (x+z,x+z,2(x-1))`, `P (1+z,x-1,x-1)`. Each field belongs to one triangle
and has the parts of it that do not belong to a neighbor. -/
structure Systems (G : (Fin 3 → ℝ) → Prop) (O A K N Q R W Z H U C B M P : Fin 3 → ℝ) : Prop where
  ABC : On2 G A C ∧ On2 G B C ∧ On3 G A B C
  ACZ : On2 G C Z ∧ On3 G A C Z
  AHZ : On1 G H ∧ On1 G Z ∧ On2 G A H ∧ On2 G A Z ∧ On2 G H Z ∧ On3 G A H Z
  APB : On1 G P ∧ On1 G B ∧ On2 G A P ∧ On2 G A B ∧ On2 G P B ∧ On3 G A P B
  BNC : On3 G B N C
  HZU : On1 G U ∧ On2 G H U ∧ On2 G Z U ∧ On3 G H Z U
  MKZ : On2 G M K ∧ On2 G M Z ∧ On3 G M K Z
  MZC : On3 G M Z C
  NMC : On1 G M ∧ On1 G C ∧ On2 G N M ∧ On2 G N C ∧ On2 G M C ∧ On3 G N M C
  NRM : On1 G R ∧ On2 G N R ∧ On2 G R M ∧ On3 G N R M
  OHU : On1 G O ∧ On2 G O H ∧ On2 G O U ∧ On3 G O H U
  PNB : On2 G P N ∧ On2 G N B ∧ On3 G P N B
  PQN : On1 G Q ∧ On2 G P Q ∧ On3 G P Q N
  QN : On2 G Q N
  WKU : On1 G W ∧ On1 G K ∧ On2 G W K ∧ On2 G K U ∧ On3 G W K U
  ZWU : On2 G Z W ∧ On2 G W U ∧ On3 G Z W U

/-- `Systems` with the corners written out. -/
def SystemsAt (G : (Fin 3 → ℝ) → Prop) (x z : ℝ) : Prop :=
  Systems G ![1, 1, 1] ![1, 0, 0] ![1, 1, 0] ![1, 0, -1] ![2, -1, -1] ![1, 1, -2] ![14, 9, 0] ![2 * x - 1, z, 0] ![2 * x - 1 - z, z, z]
    ![2 * x - 1, 2 * x - 1, 2 * z] ![x, z, x - 1] ![x + z, 0, x - 1] ![x + z, x + z, 2 * (x - 1)] ![1 + z, x - 1, x - 1]

end ThreefoldRigid
