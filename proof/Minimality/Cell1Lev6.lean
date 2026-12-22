import Minimality.Cell1LevD
import Minimality.Type24HoleAtlas
import Minimality.RimOrder

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T Minimality.Cell1E5T6 Minimality.Cell1E9EP Minimality.Cell1Lev

namespace Minimality.Cell1Lev6

variable {x : Fin 7 → ℝ³}

/-- the 6-rim `4-6-1-2-5-3` -/
def rim6 : ZMod 6 → Fin 7 := ![4, 6, 1, 2, 5, 3]

/-- up facets at `u5`: `235, 236, 346`... i.e. indices 5,6,7,8 -/
def U6 : Finset (Fin 9) := {5, 6, 7, 8}

theorem rim6_inj : Function.Injective rim6 := by decide
theorem rim6_cyc : S0xCycUD s0x_S24 rim6 U6 (Finset.univ \ U6) := by decide

/-- the perturbed view -/
noncomputable def uD (x : Fin 7 → ℝ³) (δ : ℝ) : ℝ³ := capView x (-1) 1 (eps x - δ)

/-! ### The two discharges of A550 sec. 1 -/

end Minimality.Cell1Lev6
