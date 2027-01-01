module

public import MinimalityExtra.TricappedInequalities.InnerShapeInequalities
public import MinimalityExtra.TricappedInequalities.CapFive.Inequality

/-!
# The cap `6` above the cap `5`

`capFive`: the statement `CapFive` about seven numbers. Its proof uses the region, the two lower bounds of `Y` (not the upper bound), `0 ≤ z`, and
the rows `c1`, `A`, `ten`, `E'`, `ML` (not `F0`, `X0`, `E0`, `wl`, `EL`, `LL`).
-/

@[expose] public section

namespace MinimalityExtra.TricappedCapFive

open TricappedInnerShapeInequalities

theorem shape_of_region (n : Num) (R : n.Region) (ek : n.e ≤ n.k) (W0 : n.b * n.D ≤ n.k * n.e) :
    Shape n.p n.q n.r n.s n.D n.e (1 - n.s) n.a (1 - n.r) n.b n.k n.P n.B n.J n.G where
  s0 := R.s0
  sp := R.sp
  p1 := R.p1
  q1 := R.q1
  r0 := R.r0
  r1 := R.r1
  e0 := R.e0
  es := R.es
  ek := ek
  D1 := R.D1
  sD := R.sD
  lev := by
    have h := mul_lt_mul_of_pos_left R.lev R.r0
    have e1 : n.r * (1 - n.q + (1 - n.s) / n.r) = n.r * (1 - n.q) + (1 - n.s) := by have := R.r0.ne'; field_simp
    rwa [e1] at h
  W0 := W0
  ht := rfl
  ha := rfl
  hw := rfl
  hb := rfl
  hk := rfl
  hP := rfl
  hB := rfl
  hJ := by unfold Num.J; ring
  hG := by unfold Num.G; ring

/-- **The cap `6` above the cap `5`.** -/
theorem capFive : CapFive := by
  intro n R ek W0 Y H z F X E h
  have S := shape_of_region n R ek W0
  refine lt_of_lt_of_eq (S.goal_pos (Y := Y) (z := z) (F := F) (X := X) (E := E) rfl H.bY H.DY h.z0 h.c1 h.A h.ten h.E' h.ML) ?_
  unfold Num.goal
  ring

end MinimalityExtra.TricappedCapFive
