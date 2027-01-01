module

public import MinimalityExtra.TricappedInequalities.KroneckerFiveBox

/-!
# The corner `1` above the cap `5`: the polynomials

The polynomials are written in the letters `q, r, s, a, D, t, w, x`. Four charts give these letters as fractions in five variables in the unit cube:
`w = 1 - r`, `ξ`, `λ`, `g = a / t`, and `f`, the slack of `s D ≤ p b` or of `x ≤ D`.
-/

@[expose] public section

namespace MinimalityExtra.TricappedCornerOne

open KroneckerFiveBox

/-- The letters. -/
inductive Le where
  | q | r | s | a | D | t | w | x

/-! ### The polynomials in the letters -/

/-- The numbers of `Shape` as polynomials in the letters. -/
def eq : Pol Le := .var .q
@[inherit_doc eq] def er : Pol Le := .var .r
@[inherit_doc eq] def es : Pol Le := .var .s
@[inherit_doc eq] def ea : Pol Le := .var .a
@[inherit_doc eq] def eD : Pol Le := .var .D
@[inherit_doc eq] def et : Pol Le := .var .t
@[inherit_doc eq] def ew : Pol Le := .var .w
@[inherit_doc eq] def ex : Pol Le := .var .x
@[inherit_doc eq] def one : Pol Le := .num 1
@[inherit_doc eq] def two : Pol Le := .num 2
@[inherit_doc eq] def ep : Pol Le := es + ea
@[inherit_doc eq] def eb : Pol Le := et + er * es
@[inherit_doc eq] def eh : Pol Le := eq - et
@[inherit_doc eq] def ek : Pol Le := ea + eq - et
@[inherit_doc eq] def eP : Pol Le := ek + eD
@[inherit_doc eq] def eJ : Pol Le := eq + er * es
@[inherit_doc eq] def eG : Pol Le := er + eq * ew
@[inherit_doc eq] def eM : Pol Le := es * eq - ep * et
@[inherit_doc eq] def ec : Pol Le := eM + es * eD
@[inherit_doc eq] def eL : Pol Le := eM - et * eD + ea * er
@[inherit_doc eq] def eS : Pol Le := es + ex
@[inherit_doc eq] def eN : Pol Le := ea * et + es * eD
@[inherit_doc eq] def eK : Pol Le := ea * (ep + eq) + ep * eD
@[inherit_doc eq] def eF : Pol Le := eb * (ea * ep * eP + ec * eM) - eK * es * eL
@[inherit_doc eq] def eU : Pol Le := ep * eD * eN - ec * (ep * es * eD - eM * eb)

/-- The differences that are negative in the region. -/
def wallX : Pol Le := et - er * ex
@[inherit_doc wallX] def wallG : Pol Le := eq * (eb * eD) - eM * eG
@[inherit_doc wallX] def wallQ : Pol Le := eq - one

/-- The polynomials of `Tests`. -/
def tPh5 : Pol Le := eD * eF + eP * eU
@[inherit_doc tPh5] def tCo : Pol Le := ek * eb * ec - es * eD * eL
@[inherit_doc tPh5] def tG0 : Pol Le :=
  ea * ep * eP * (eh * es * eL + eS * (et * eJ + eh * er * (es - et))) - (eq * eS - eh * et + eh * ea) * (eK * es * eL - ec * eM * eb)
@[inherit_doc tPh5] def tG1 : Pol Le :=
  ea * ep * (eD * (es * (eq * ea) * es * eL + eS * (et * (ep - es * eq) * eJ + es * (eq * ea) * er * (es - et))) - eS * et * (one - eq) * eM * ec) -
    (et * (ep - es * eq) * eS + es * (eq * ea) * (eS - et) + es * (eq * ea) * ea) * (ep * es * eD * eL - ec * eM * eb)
@[inherit_doc tPh5] def tY2 : Pol Le := ep * eD + ec * eb - es * eK
@[inherit_doc tPh5] def tZ3 : Pol Le := eK * (es * eD * eD - es * ec * (eb * er + eD * ew)) + eM * eD * (ep * eD + eb * ec)
@[inherit_doc tPh5] def tZ4 : Pol Le := eK * (eD * (ec + ep) - ec * es * er) + ec * eM * eD
@[inherit_doc tPh5] def tT0 : Pol Le :=
  eD * (et * eS * eK + eh * (eS * eK - et * eK - ea * eM * eS)) * ep * es - ec * eP * eS * (et * (one - eq) * eK + ep * es * ea * eb * eh)
@[inherit_doc tPh5] def tT5 : Pol Le :=
  eD * (et * (two * ep * es - eM) * eS * eK + es * (two * ep * eh - eM) * (eS * eK - et * eK - ea * eM * eS)) * ep * es -
    ec * eP * eS * (et * (one - eq) * (two * ep * es) * eK + ep * es * ea * eb * (es * (two * ep * eh - eM)))

/-! ### The charts -/

/-- The variables and `1`, `r = 1 - w`. -/
def vw : Pol Ix := .var .a
@[inherit_doc vw] def vξ : Pol Ix := .var .b
@[inherit_doc vw] def vl : Pol Ix := .var .c
@[inherit_doc vw] def vg : Pol Ix := .var .d
@[inherit_doc vw] def vf : Pol Ix := .var .e
@[inherit_doc vw] def v1 : Pol Ix := .num 1
@[inherit_doc vw] def vr : Pol Ix := v1 - vw

/-- `s D`, if `t` is given and `D` is between `r` and the wall `s D = p b`. -/
def sD (t : Pol Ix) : Pol Ix := vr * (v1 - t) + vf * (vg * t * vr + (v1 - t + vg * t) * t * vw)

/-- The letters in a chart. -/
def chart (t : Pol Ix) (D q x : Fr) : Le → Fr
  | .q => q
  | .r => ⟨vr, 0⟩
  | .s => ⟨v1 - t, 0⟩
  | .a => ⟨vg * t, 0⟩
  | .D => D
  | .t => ⟨t, 0⟩
  | .w => ⟨vw, 0⟩
  | .x => x

/-- `t` in the charts. -/
def t₁ : Pol Ix := vl * vr * vξ
@[inherit_doc t₁] def t₂ : Pol Ix := vl * vr * vr * vξ
@[inherit_doc t₁] def t₅ : Pol Ix := vl * vr * vr * vξ * (v1 + .num 2 * vr)

/-- `r ≤ D`, `x = ξ D`. -/
def σ₁ : Le → Fr := chart t₁ ⟨sD t₁, 1⟩ ⟨v1 - t₁ - (v1 - vξ) * sD t₁, 1⟩ ⟨vξ * sD t₁, 1⟩
/-- `D ≤ r`, `x = ξ r`. -/
def σ₂ : Le → Fr := chart t₂ ⟨vr * (v1 - (v1 - vξ) * vf), 0⟩ ⟨v1 - vr * (v1 - vξ) * (v1 - vf), 0⟩ ⟨vr * vξ, 0⟩
/-- `r ≤ D`, `x = ξ`. -/
def σ₃ : Le → Fr := chart t₁ ⟨sD t₁, 1⟩ ⟨(v1 - t₁) * (v1 + vξ) - sD t₁, 1⟩ ⟨vξ, 0⟩
/-- `r ≤ D ≤ r (1 + 2 r)`, `x = ξ r (1 + 2 r)`. -/
def σ₅ : Le → Fr := chart t₅ ⟨sD t₅, 1⟩ ⟨(v1 - t₅) * (v1 + vr * vξ * (v1 + .num 2 * vr)) - sD t₅, 1⟩ ⟨vr * vξ * (v1 + .num 2 * vr), 0⟩

/-- The numerators of polynomials in a chart with a given `s`. -/
def nums (t : Pol Ix) (σ : Le → Fr) : List (Pol Le) → List (Pol Ix)
  | [] => []
  | e :: l => (Pol.fr (v1 - t) σ e).n :: nums t σ l

/-- The upper and the lower half of the unit cube for `w`, and two quarters. -/
def W₀ : Box := ⟨⟨0, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, 1⟩⟩
@[inherit_doc W₀] def W₁ : Box := ⟨⟨0, 0, 0, 0, 0⟩, ⟨2, 1, 1, 1, 1⟩⟩
@[inherit_doc W₀] def W₂ : Box := ⟨⟨1, 0, 0, 0, 0⟩, ⟨2, 1, 1, 1, 1⟩⟩
@[inherit_doc W₀] def W₃ : Box := ⟨⟨2, 0, 0, 0, 0⟩, ⟨4, 1, 1, 1, 1⟩⟩
@[inherit_doc W₀] def W₄ : Box := ⟨⟨3, 0, 0, 0, 0⟩, ⟨4, 1, 1, 1, 1⟩⟩

end MinimalityExtra.TricappedCornerOne
