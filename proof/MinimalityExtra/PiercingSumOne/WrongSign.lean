module

public import MinimalityExtra.PiercingSumOne.Numbers
public import MinimalityExtra.PiercingSumOne.FailedCap
public import MinimalityExtra.CappedOctahedron.Statements12

/-!
# A wrong sign, if the piercing numbers have the sum one

- `Numbers.caps`: all six caps follow from the conditions `Numbers`.
- `locallyForPiercingSumOneAndWrongSign`: the theorem for the solid.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra

namespace MinimalityExtra.CappedNumbers

open FailedCap

theorem Numbers.guardSys {c r D : Fin 3 → ℝ} {X : Fin 3 → Fin 3 → ℝ} (N : Numbers c r D X) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    GuardSys (c i) (c j) (c k) (X i j) (X i k) (X j i) (X j k) (X k i) (X k j) (r i) (r j) (r k) (D i) (D j) (D k) := by
  have rows : RowSys (c i) (c j) (c k) (X i j) (X i k) (X j i) (X j k) (X k i) (X k j) (r i) (r j) (r k) (D i) (D j) (D k) :=
    { hp := N.c_pos i, hq := N.c_pos j, hz := N.c_pos k, sum := N.sum i j k hij hjk hik
      hra := N.r_pos i, hrb := N.r_pos j, hrk := N.r_pos k, hA := N.D_pos i, hB := N.D_pos j, hK := N.D_pos k
      row_a := N.row i j k hij hjk hik, row_b := N.row j i k hij.symm hik hjk, row_k := N.row k i j hik.symm hij hjk.symm
      hx := N.entry i j k hij hjk hik, hw := N.entry i k j hik hjk.symm hij, hl := N.entry j i k hij.symm hik hjk
      hv := N.entry j k i hjk hik.symm hij.symm, hj := N.entry k i j hik.symm hij hjk.symm, hy := N.entry k j i hjk.symm hij.symm hik.symm
      Ga := by linarith [N.pair i j k hij hjk hik]
      Gb := by linarith [N.pair j i k hij.symm hik hjk]
      Gk := by linarith [N.pair k i j hik.symm hij hjk.symm] }
  have S := rows.sixSeg (N.segment i j k hij hjk hik) (N.segment k i j hik.symm hij hjk.symm) (N.segment j k i hjk hik.symm hij.symm)
    (N.segment i k j hik hjk.symm hij) (N.segment j i k hij.symm hik hjk) (N.segment k j i hjk.symm hij.symm hik.symm)
  constructor
  case rows => exact rows
  case seg => exact S
  all_goals
    first
    | exact N.cap i j k hij hjk hik
    | exact N.cap i k j hik hjk.symm hij
    | exact N.cap j i k hij.symm hik hjk
    | exact N.cap j k i hjk hik.symm hij.symm
    | exact N.cap k i j hik.symm hij hjk.symm
    | exact N.cap k j i hjk.symm hij.symm hik.symm
    | exact N.edge i j k hij hjk hik
    | exact N.edge i k j hik hjk.symm hij
    | exact N.edge j i k hij.symm hik hjk
    | exact N.edge j k i hjk hik.symm hij.symm
    | exact N.edge k i j hik.symm hij hjk.symm
    | exact N.edge k j i hjk.symm hij.symm hik.symm

/-- The conditions imply all six caps. -/
theorem Numbers.caps {c r D : Fin 3 → ℝ} {X : Fin 3 → Fin 3 → ℝ} (N : Numbers c r D X) : Caps c D X :=
  fun _ _ _ hij hjk hik => (N.guardSys hij hjk hik).cap

theorem _root_.MinimalityExtra.locallyForPiercingSumOneAndWrongSign : LocallyForPiercingSumOneAndWrongSign :=
  fun _ _ ten hq B hs _ _ hij _ hm w => locally_of_wrong_sign (fun _ _ _ _ N => N.caps) ten hq B hs hij hm w

end MinimalityExtra.CappedNumbers

/-- info: 'MinimalityExtra.locallyForPiercingSumOneAndWrongSign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.locallyForPiercingSumOneAndWrongSign
