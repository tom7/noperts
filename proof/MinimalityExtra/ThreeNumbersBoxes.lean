module

public import MinimalityExtra.BoxCertificate

/-!
# Box certificates for the inequality in three numbers

The rows, the ten boxes and the test. The meaning of the rows is in `ThreeNumbers.lean`.
-/

@[expose] public section

namespace MinimalityExtra.ThreeNumbers

open BoxCertificate Term

/-- The rows, all nonnegative if the claim fails. The variables are `f = t / (t + ρ)`, `m = t + ρ` and `τ`. Rows 0 to 3: the two quotients are at most the third one, with the two lower bounds
for the number `s₀`. Rows 4 and 5: the constraints. -/
def rows : List Row :=
  let f := var 0; let m := var 1; let T := var 2; let I := num 1; let O := num 0
  let t := f * m; let r := (I - f) * m; let u := I - r; let L0 := u * T; let g := I + L0; let K := g - t; let R := r + L0
  let D := I - t - T * L0
  let H := (I + r) * g * K + num 2 * r * g - u * t
  let Ls := K * (num 126 * r + num 63 * T * u + num 28 * (I + r) * T * t) - num 40 * T * t
  let Lm := K * (num 126 * u * T - num 126 * t + num 63 * u + num 28 * (I + r) * t) - num 40 * t
  let A1 := T * f * (u * K + r * R) + (I - f) * K * (I - T * g)
  let C1 := T * f * K * H
  let A2 := (I - f) * L0 * (t + T * g)
  let C2 := D * f * H
  [![num 40 * T * C1 - Ls * A1, O, O], ![num 40 * C1 - Lm * A1, O, O], ![num 40 * T * C2 - Ls * A2, O, O], ![num 40 * C2 - Lm * A2, O, O],
   ![T * u * (u - t) - (r + T * t) * R, O, O], ![u - t - T * R, O, O]]

/-- The ten boxes, for `0 ≤ f ≤ 1`, `0 ≤ m ≤ 1`, `1/2 ≤ τ ≤ 1`, in eighths. -/
def cover : Cover :=
  (.cut 0 4
    (.cut 1 4
    (.leaf [(0, 6823, []), (1, 965, []), (2, 10000, []), (3, 239, [])])
    (.leaf [(4, 10000, [])]))
    (.cut 1 4
    (.cut 2 6
    (.cut 0 6
    (.cut 1 2
    (.leaf [(1, 10000, []), (3, 4108, [])])
    (.cut 2 5
    (.leaf [(0, 10000, [])])
    (.leaf [(0, 7063, []), (1, 2797, []), (2, 10000, [])])))
    (.leaf [(0, 10000, []), (1, 3868, []), (2, 8649, [])]))
    (.leaf [(1, 2610, []), (2, 10000, []), (3, 131, [])]))
    (.cut 2 6
    (.cut 0 6
    (.leaf [(0, 10000, []), (2, 9592, [])])
    (.leaf [(0, 10000, []), (2, 7659, [])]))
    (.leaf [(5, 10000, [])]))))

set_option maxRecDepth 100000 in
theorem check_cover : cover.check 8 1 rows ![num 1, num 0, num 0] [(0, 8), (0, 8), (4, 8)] = true := by decide +kernel

end MinimalityExtra.ThreeNumbers
