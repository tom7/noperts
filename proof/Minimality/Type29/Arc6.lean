module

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

end QuadView

end Minimality.H29
