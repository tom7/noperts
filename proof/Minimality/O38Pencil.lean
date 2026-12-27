module

public import Minimality.B17Bridge
public import Minimality.Type24VVFree
public import Minimality.Type24ViewGen
public import Minimality.WallU36
public import Minimality.EdgeOrbitMirror
public import Minimality.Res236K

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17
open Minimality.ChainAssembly Minimality.T24.HC Minimality.B17Bridge

namespace Minimality.O38Pencil

variable {x : Fin 7 → ℝ³}

/-! ## Gram data `A = x0-x1, B = x2-x1, C = x6-x1` -/

noncomputable def gG (x : Fin 7 → ℝ³) : ℝ := ⟪x 0 - x 1, x 0 - x 1⟫

/-! ## rim lemmas (lex views) -/

/-- facet `t` lex-up at the lex view `(b, d1, d2)` -/
def LP (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³) (t : Fin 9) : Prop :=
  LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d1⟫ ⟪F.N t, d2⟫
/-- facet `t` lex-down -/
def LN (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³) (t : Fin 9) : Prop :=
  LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d1⟫) (-⟪F.N t, d2⟫)
/-- the lex depth triple of the vertex `v` -/
noncomputable def zt (x : Fin 7 → ℝ³) (b d1 d2 : ℝ³) (v : Fin 7) : ℝ × ℝ × ℝ :=
  (⟪x v, b⟫, ⟪x v, d1⟫, ⟪x v, d2⟫)

theorem lexAny_core (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³) {k : ℕ} [NeZero k] (c : ZMod k → Fin 7) (hk : 4 ≤ k)
    (hinj : Function.Injective c) (U Dn : Finset (Fin 9)) (hcyc : S0xCycUD s0x_S24 c U Dn)
    (hU : ∀ t ∈ U, LP F b d1 d2 t) (hD : ∀ t ∈ Dn, LN F b d1 d2 t) (cls : List (List (ℕ × ℕ)))
    (hc : CnfP (fun p : ℕ × ℕ => LexLt3 (zt x b d1 d2 (c p.1)) (zt x b d1 d2 (c p.2))) cls)
    (hok : cnfRU k cls = true) : Gen.LexAny F :=
  ⟨k, inferInstance, c, U, Dn, b, d1, d2, hk, hinj, hcyc, hU, hD,
    robUniLex_of_cnf (fun i => zt x b d1 d2 (c i)) cls hc hok⟩

section rims
variable (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³)

local notation "Z" => zt x b d1 d2

end rims

/-! ## the reduction (10) -/

open Filter Topology

end Minimality.O38Pencil
