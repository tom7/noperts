# Nopert #231

Nopert #231 is a convex polyhedron with 20 vertices and 27 faces (2 pentagons,
20 triangles, 5 planar quadrilaterals) and fivefold symmetry about the z axis.
This directory defines it, and `../CompactNopert231` proves that it is a nopert:

```lean
theorem CompactNopert231.isNopert (P : C5Model) : IsNopert P.verts
theorem CompactNopert231.isNopert_exactVerts : IsNopert exactVerts
theorem CompactNopert231.isNopert_ideal231 : IsNopert Ideal231.model.verts
```

* `Vertices.lean`: the numbers, `rationalVertices` and `seedVertex`.
* `SolidModel.lean`: a `C5Model` is a solid whose vertices are four real seeds,
  rotated by 2πk/5 about z, with every vertex within `modelErrorQ` = 6·10⁻¹⁶ of
  the rational vertices. It is the `CyclicModel` of
  `../Pipeline/FivefoldModel.lean` for this solid, and `exactVerts` are the
  vertices of the one with the rational seeds.
* `Ideal231.lean`: the `C5Model` whose quadrilaterals are exactly planar
  (`quad_planar`): the height of seed 1 is chosen for this.
