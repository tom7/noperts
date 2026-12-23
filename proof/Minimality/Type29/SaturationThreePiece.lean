module

public import Minimality.Type29.ChamberResidual

@[expose] public section

open Finset Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S
open scoped RealInnerProductSpace

namespace Minimality.H29
noncomputable section
set_option maxHeartbeats 4000000

variable {x : Fin 7 → ℝ³}

private def a0 : ℝ := (-1348197463 / 500000000)
private def b0 : ℝ := (83854391 / 50000000)
private def h0 : ℝ := (1851803643 / 1000000000)
private def h2 : ℝ := (1212412877 / 1000000000)
private def s : ℝ := (95088951 / 100000000)
private def t : ℝ := (85470733 / 1000000000)

private def p : ℝ := NF29.P0_sp a0 b0 h0 s t
private def D : ℝ := NF29.D035_sp a0 b0 h0 s t
private def K : ℝ := t*(h0-1)+p
private def d : ℝ := ((1-t)*(-a0)-s*b0)/K
private def r : ℝ := ((1-s)*(1-b0-h0)-t*a0)/D
private def l : ℝ := K*r/(K+b0)
private def E : ℝ := d/r
private def S : ℝ := s+t-1
private def W (e : ℝ) : ℝ := -d+r*e

end
end Minimality.H29
