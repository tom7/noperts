# Nopert #231

Nopert #231 is a convex polyhedron with 20 vertices and 27 faces (2 pentagons,
20 triangles, 5 planar quadrilaterals) and fivefold symmetry about the z axis.
`Definition.lean` defines it and needs only Mathlib. `../CompactNopert231` proves
that it is a nopert:

```lean
theorem CompactNopert231.isNopert {s : Fin 4 → ℝ³}
    (hs : ∀ j i, |s j i - seedVertex j i| ≤ 1 / 10 ^ 13) : IsNopert (verts s)
theorem CompactNopert231.isNopert_nopert231 : IsNopert nopert231
```

* `Definition.lean`: the table of the four seeds, `seedVertex`; the solid with
  the seeds `s`, `verts s`; and #231, `nopert231`. Its quadrilaterals are exactly
  planar (`CompactNopert231.quad_planar`).

The other files are the old definitions. `../CompactNopert231/Bridge.lean` proves
that they are special cases:

* `Vertices.lean`: the rounded vertices, `rationalVertices`.
* `SolidModel.lean`: a `C5Model` is a solid whose vertices are four real seeds,
  rotated by 2πk/5 about z, with every vertex within `modelErrorQ` = 6·10⁻¹⁶ of
  the rational vertices. It is the `CyclicModel` of
  `../Pipeline/FivefoldModel.lean` for this solid, and `exactVerts` are the
  vertices of the one with the rational seeds.
* `Ideal231.lean`: `Ideal231.model` is the `C5Model` that is equal to `nopert231`.
