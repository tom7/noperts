module

public import SeptopertShell.Basic
public import SeptopertShell.View
public import SeptopertShell.Poly
public import SeptopertShell.IPoly
public import SeptopertShell.Bern
public import SeptopertShell.Slab
public import SeptopertShell.Parse

/-!
# Slabs of Rupert shapes next to the Septopert island

Shapes of the Septopert family with the parameters `(P/A, C/A, E/A)` (`SeptopertShell.shellVerts`). A *slab* is a box of such shapes
in a polynomial chart, with one passage for all of them: a rational polynomial witness in the coordinates `(x₀, x₁, δ)` of the box, that
is, a view `v`, an inner rotation `Q = Cayley(c) · M₀` and a translation `t`. On the box `0 < v 2`, and every inner vertex `Q p + t` lies,
seen along `v`, inside a triangle of outer vertices. These are polynomial inequalities with rational coefficients, and they are proved
with exact centered-form or Bernstein bounds and subdivision. Then every shape in the box is Rupert (`SlabData.isRupert_of_check`, from
`isRupert_of_view`). The program `checkSeptopertShellSlab` checks such certificates.

This is a tool only. That the island of Septopert Classic is enclosed follows from exact inequalities, without certificates: see
`MinimalityExtra.SeptopertRegionIsEnclosed`.
-/
