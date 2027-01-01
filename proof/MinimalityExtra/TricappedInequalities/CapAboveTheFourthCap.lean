module

public import MinimalityExtra.TricappedInequalities.SixNumberLargeEta
public import MinimalityExtra.TricappedInequalities.InnerShapeInequalities

/-!
# Parallel sides: the cap `6` above the cap `4`

The statement `CapFour` about seven numbers, from the inequality in six numbers.
-/

@[expose] public section

namespace MinimalityExtra.TricappedInnerShapeInequalities

/-- **The cap `6` above the cap `4`.** -/
theorem capFour : CapFour := by
  intro n R Y HY z F X E H
  have N := signs R
  have hq0 : 0 < n.q := N.q0
  have c5 := H.EL
  have tests : 0 ≤ n.jj ∧ ((0 < SixNumbers.Shape.value₁ n.p n.q n.r n.s n.e n.jj ∧ 0 < SixNumbers.Shape.slope₁ n.p n.q n.r n.s n.e n.jj) ∨
      (0 < SixNumbers.Shape.value₂ n.p n.q n.r n.s n.D n.e n.jj ∧ 0 < SixNumbers.Shape.slope₂ n.p n.q n.r n.s n.D n.e n.jj ∧
        0 < SixNumbers.Shape.edge₂ n.p n.q n.r n.s n.D n.e n.jj ∧ 0 < SixNumbers.Shape.height₂ n.p n.q n.r n.s n.D n.e n.jj)) := by
    refine ⟨(jj_nonneg R).le, ?_⟩
    by_cases h : n.e ≤ n.k
    · exact SixNumbers.corner_tests R.s0 R.sp R.p1 hq0 R.q1 R.r0 R.r1 R.e0 R.es h R.sD R.lev.le R.D1 (by rw [Num.jj, ite_eq_left h]; exact le_rfl)
    · exact SixNumbers.corner_tests_large R.s0 R.sp R.p1 hq0 R.q1 R.r0 R.r1 R.e0 R.es (not_le.1 h) R.sD R.lev.le R.D1 (by
          rw [Num.jj, ite_eq_right h]; exact le_max_right _ _)
  exact SixNumbers.target_of_tests R.s0 R.sp R.p1 R.q1 R.r0 R.r1 R.e0 (a := n.a) (b := n.b) (B := n.B) (k := n.k) (P := n.P) (J := n.J) (G :=
      n.G) (ρ := n.rho)
    rfl rfl rfl rfl rfl rfl rfl rfl R.lev.le R.D1 tests.1 tests.2 (max_le HY.bY.le HY.DY.le) H.z0 H.c1 H.ten (by linarith [H.E']) H.A (by linarith)

end MinimalityExtra.TricappedInnerShapeInequalities
