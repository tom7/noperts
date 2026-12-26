module

public import MathlibSubset
public import Minimality.TailClassALits
public import Minimality.TailK2Closed
public import Minimality.Type29.QuadViews

/-!
# Type 29: the facet-015 arc as a six-way split, and the rim rows at five views
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM Minimality.LexCell Minimality.GenQuad

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

open StageG StageGL5

namespace QuadView

/-- The letters `a = -a0, b = b0, h = h0, c = -a2, e = -b2, k = h2` and `s, t` of a type-29 solid. -/
structure Lt (N : NF29 x) (a b h c e k s t : ℝ) : Prop where
  ha : a = -N.a0
  hb : b = N.b0
  hh : h = N.h0
  hc : c = -N.a2
  he : e = -N.b2
  hk : k = N.h2
  hs : s = N.s
  ht : t = N.t

/-- The facing `ff N v1 v2 v3 t` as an explicit polynomial in the letters. -/
def ffp (a b h c e k s t v1 v2 v3 : ℝ) : Fin 9 → ℝ :=
  ![v1 * (k * b - h * (-e)) + v2 * (h * (-c) - k * (-a)) + v3 * ((-a) * (-e) - (-c) * b),
    v1 * h - v3 * (-a),
    v1 * (b * (1 - k) - (-e) * (1 - h)) + v2 * ((-c) * (1 - h) - (-a) * (1 - k)) - v3 * ((-a) * (-e) - (-c) * b),
    v1 * (1 - b - h) + (v2 + v3) * (-a),
    v2 * k - v3 * (-e),
    v3,
    (v1 + v3) * (-e) + v2 * (1 - (-c) - k),
    v2 * (s - 1) - (v1 + v3) * t,
    v1 * (t - 1) - (v2 + v3) * s]

theorem ffp_0 (a b h c e k s t v1 v2 v3 : ℝ) : ffp a b h c e k s t v1 v2 v3 0 =
    v1 * (k * b - h * (-e)) + v2 * (h * (-c) - k * (-a)) + v3 * ((-a) * (-e) - (-c) * b) := rfl
theorem ffp_1 (a b h c e k s t v1 v2 v3 : ℝ) : ffp a b h c e k s t v1 v2 v3 1 = v1 * h - v3 * (-a) := rfl
theorem ffp_2 (a b h c e k s t v1 v2 v3 : ℝ) : ffp a b h c e k s t v1 v2 v3 2 =
    v1 * (b * (1 - k) - (-e) * (1 - h)) + v2 * ((-c) * (1 - h) - (-a) * (1 - k)) - v3 * ((-a) * (-e) - (-c) * b) := rfl
theorem ffp_3 (a b h c e k s t v1 v2 v3 : ℝ) : ffp a b h c e k s t v1 v2 v3 3 = v1 * (1 - b - h) + (v2 + v3) * (-a) := rfl
theorem ffp_4 (a b h c e k s t v1 v2 v3 : ℝ) : ffp a b h c e k s t v1 v2 v3 4 = v2 * k - v3 * (-e) := rfl
theorem ffp_5 (a b h c e k s t v1 v2 v3 : ℝ) : ffp a b h c e k s t v1 v2 v3 5 = v3 := rfl
theorem ffp_6 (a b h c e k s t v1 v2 v3 : ℝ) : ffp a b h c e k s t v1 v2 v3 6 = (v1 + v3) * (-e) + v2 * (1 - (-c) - k) := rfl
theorem ffp_7 (a b h c e k s t v1 v2 v3 : ℝ) : ffp a b h c e k s t v1 v2 v3 7 = v2 * (s - 1) - (v1 + v3) * t := rfl
theorem ffp_8 (a b h c e k s t v1 v2 v3 : ℝ) : ffp a b h c e k s t v1 v2 v3 8 = v1 * (t - 1) - (v2 + v3) * s := rfl

theorem ff_eq {N : NF29 x} {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (v1 v2 v3 : ℝ) (i : Fin 9) :
    ff N v1 v2 v3 i = ffp a b h c e k s t v1 v2 v3 i := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [ff_0, ffp_0]; ring
  · rw [ff_1, ffp_1]; ring
  · rw [ff_2, ffp_2]; ring
  · rw [ff_3, ffp_3]; ring
  · rw [ff_4, ffp_4]; ring
  · rw [ff_5, ffp_5]
  · rw [ff_6, ffp_6]; ring
  · rw [ff_7, ffp_7]
  · rw [ff_8, ffp_8]

/-- The facings of a view in the frame `x 4 - x 1`, `x 5 - x 1`, `x 3 - x 1`. -/
theorem inner_N_Y {N : NF29 x} {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (v1 v2 v3 : ℝ) (i : Fin 9) :
    ⟪(s0x_fac29 N.facets).N i, Y N v1 v2 v3⟫ = N.D ^ 2 * ffp a b h c e k s t v1 v2 v3 i := by
  rw [inner_Y, ff_eq L]

/-- `inner_N_Y` with the view written out. -/
theorem inner_N_neg {N : NF29 x} {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (v1 v2 v3 : ℝ) (i : Fin 9) :
    ⟪(s0x_fac29 N.facets).N i, -(v1 • (x 4 - x 1) + v2 • (x 5 - x 1) + v3 • (x 3 - x 1))⟫ =
      N.D ^ 2 * ffp a b h c e k s t v1 v2 v3 i :=
  inner_N_Y L v1 v2 v3 i

/-- The tilt value of facet `t` along `w`. -/
noncomputable abbrev tl (N : NF29 x) (w : ℝ³) (t : Fin 9) : ℝ := ⟪(s0x_fac29 N.facets).N t, w⟫
/-- A facet is down (facing polynomial `f`), or a tie turned down by the tilt. -/
def dnF (f tl : ℝ) : Prop := f < 0 ∨ (f = 0 ∧ tl < 0)
/-- A facet is up (facing polynomial `f`), or a tie turned up by the tilt. -/
def upF (f tl : ℝ) : Prop := 0 < f ∨ (f = 0 ∧ 0 < tl)

theorem Dn_of_p {N : NF29 x} {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {v1 v2 v3 : ℝ} {w : ℝ³} {i : Fin 9}
    (hp : dnF (ffp a b h c e k s t v1 v2 v3 i) (tl N w i)) : Dn N v1 v2 v3 w i := by
  unfold Dn; rw [ff_eq L]; exact hp
theorem Up_of_p {N : NF29 x} {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {v1 v2 v3 : ℝ} {w : ℝ³} {i : Fin 9}
    (hp : upF (ffp a b h c e k s t v1 v2 v3 i) (tl N w i)) : Up N v1 v2 v3 w i := by
  unfold Up; rw [ff_eq L]; exact hp
theorem Dn_edge {N : NF29 x} {v1 v2 v3 : ℝ} {w : ℝ³} {i : Fin 9} (h0 : ff N v1 v2 v3 i = 0) (h : tl N w i < 0) :
    Dn N v1 v2 v3 w i := Or.inr ⟨h0, h⟩

/-! ### Part 2: the five views (row orientation: `v3 > 0` or `v3 = 0`, 012, 015, 023, 035 down at `Y`).
`vBE`: line 015/124, `vBI`: 015/356, `vDF`: 035/1456, `vBG`: 015/234, `vDG`: 035/234.  The arc ends are `P = -vBE`, `Q = -vBG`. -/

def vDG1 (a c e k : ℝ) : ℝ := (-a*(c + e - k + 1))
def vDG2 (a b h e : ℝ) : ℝ := (-e*(a - b - h + 1))
def vDG3 (a b h c e k : ℝ) : ℝ := (a*e + b*c - b*k + b + c*h - c - h*k + h + k - 1)
noncomputable def YDG (N : NF29 x) (a b h c e k : ℝ) : ℝ³ := Y N (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k)

/-- **Rows at the view DG** (rim 1435).  Edge-on facets (3, 6) are handled by the tilt `w = (x 1 - x 3)`; the others are given as explicit
polynomials. -/
theorem rows_DG (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (h3 : 0 < vDG3 a b h c e k)
    (f0 : dnF (ffp a b h c e k s t (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k) 0) (tl N (x 1 - x 3) 0))
    (f1 : dnF (ffp a b h c e k s t (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k) 1) (tl N (x 1 - x 3) 1))
    (f2 : dnF (ffp a b h c e k s t (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k) 2) (tl N (x 1 - x 3) 2))
    (f4 : dnF (ffp a b h c e k s t (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k) 4) (tl N (x 1 - x 3) 4))
    (f7 : upF (ffp a b h c e k s t (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k) 7) (tl N (x 1 - x 3) 7))
    (f8 : upF (ffp a b h c e k s t (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k) 8) (tl N (x 1 - x 3) 8)) :
    ⟪x 1, YDG N a b h c e k⟫ ≤ ⟪x 4, YDG N a b h c e k⟫ ∧ ⟪x 1, YDG N a b h c e k⟫ ≤ ⟪x 5, YDG N a b h c e k⟫ ∧ ⟪x 3, YDG N a b h c e k⟫ ≤ ⟪x 4, YDG N a b h c e k⟫ ∧ ⟪x 3, YDG N a b h c e k⟫ ≤ ⟪x 5, YDG N a b h c e k⟫ := by
  have e3 : ff N (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k) 3 = 0 := by
    rw [ff_eq L]; simp only [ffp_3, vDG1, vDG2, vDG3]; ring
  have t3 : tl N (x 1 - x 3) 3 < 0 := facet_lt (by decide) (by decide)
  have e6 : ff N (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k) 6 = 0 := by
    rw [ff_eq L]; simp only [ffp_6, vDG1, vDG2, vDG3]; ring
  have t6 : tl N (x 1 - x 3) 6 < 0 := facet_lt (by decide) (by decide)
  exact rows1435 N hN (v1 := vDG1 a c e k) (v2 := vDG2 a b h e) (v3 := vDG3 a b h c e k) (x 1 - x 3) h3
    (Dn_of_p L f0) (Dn_of_p L f1) (Dn_of_p L f2) (Dn_edge e3 t3) (Dn_of_p L f4) (Dn_edge e6 t6) (Up_of_p L f7) (Up_of_p L f8)

end QuadView

end Minimality.H29
