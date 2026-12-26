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
