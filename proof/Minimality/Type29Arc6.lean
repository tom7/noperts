module

public import Minimality.Type29QuadViews
public import Minimality.Type29ArcView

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
open Minimality.ArcView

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

/-- The six Gram entries of the corner frame `U = x3 - x6`, `B = x4 - x6`, `C = x5 - x6`. -/
structure GramEq (N : NF29 x) (UU BB CC UB UC BC : ℝ) : Prop where
  hUU : UU = ⟪x 3 - x 6, x 3 - x 6⟫
  hBB : BB = ⟪x 4 - x 6, x 4 - x 6⟫
  hCC : CC = ⟪x 5 - x 6, x 5 - x 6⟫
  hUB : UB = ⟪x 3 - x 6, x 4 - x 6⟫
  hUC : UC = ⟪x 3 - x 6, x 5 - x 6⟫
  hBC : BC = ⟪x 4 - x 6, x 5 - x 6⟫

/-- The linear form of `row_frame`: `S (x_j - x_i) = α U + β B + γ C`, `S Y = -(u U + q B + r C)`. -/
def lfrm (α β γ u q r UU BB CC UB UC BC : ℝ) : ℝ :=
  α * u * UU + β * q * BB + γ * r * CC + (α * q + β * u) * UB + (α * r + γ * u) * UC + (β * r + γ * q) * BC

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
theorem Up_edge {N : NF29 x} {v1 v2 v3 : ℝ} {w : ℝ³} {i : Fin 9} (h0 : ff N v1 v2 v3 i = 0) (h : 0 < tl N w i) :
    Up N v1 v2 v3 w i := Or.inr ⟨h0, h⟩

/-! ### Part 1: the six-way split -/

/-- `upw f g`: `f, g ≥ 0`, one strict (the facing hypothesis `hU` of `arc015_false`). -/
def upw (f g : ℝ) : Prop := 0 ≤ f ∧ 0 ≤ g ∧ (0 < f ∨ 0 < g)
/-- `dnw f g`: `f, g ≤ 0`, one strict. -/
def dnw (f g : ℝ) : Prop := f ≤ 0 ∧ g ≤ 0 ∧ (f < 0 ∨ g < 0)

/-- The facing hypotheses at the two ends `p = (p1,p2,p3)` and `q = (q1,q2,q3)` of the arc, as polynomials. -/
def ArcFacing (a b h c e k s t p1 p2 p3 q1 q2 q3 : ℝ) : Prop :=
  ffp a b h c e k s t p1 p2 p3 1 = 0 ∧ ffp a b h c e k s t q1 q2 q3 1 = 0 ∧
  upw (ffp a b h c e k s t p1 p2 p3 2) (ffp a b h c e k s t q1 q2 q3 2) ∧
  upw (ffp a b h c e k s t p1 p2 p3 3) (ffp a b h c e k s t q1 q2 q3 3) ∧
  upw (ffp a b h c e k s t p1 p2 p3 4) (ffp a b h c e k s t q1 q2 q3 4) ∧
  dnw (ffp a b h c e k s t p1 p2 p3 5) (ffp a b h c e k s t q1 q2 q3 5) ∧
  dnw (ffp a b h c e k s t p1 p2 p3 6) (ffp a b h c e k s t q1 q2 q3 6) ∧
  dnw (ffp a b h c e k s t p1 p2 p3 8) (ffp a b h c e k s t q1 q2 q3 8)

theorem inner_nonneg_ff {N : NF29 x} {v1 v2 v3 : ℝ} {i : Fin 9} (h : 0 ≤ ff N v1 v2 v3 i) :
    0 ≤ ⟪(s0x_fac29 N.facets).N i, Y N v1 v2 v3⟫ := by
  rw [inner_Y]; exact mul_nonneg (stageG_D2pos N).le h
theorem inner_nonpos_ff {N : NF29 x} {v1 v2 v3 : ℝ} {i : Fin 9} (h : ff N v1 v2 v3 i ≤ 0) :
    ⟪(s0x_fac29 N.facets).N i, Y N v1 v2 v3⟫ ≤ 0 := by
  rw [inner_Y]; exact mul_nonpos_of_nonneg_of_nonpos (stageG_D2pos N).le h
theorem inner_pos_ff {N : NF29 x} {v1 v2 v3 : ℝ} {i : Fin 9} (h : 0 < ff N v1 v2 v3 i) :
    0 < ⟪(s0x_fac29 N.facets).N i, Y N v1 v2 v3⟫ := by
  rw [inner_Y]; exact mul_pos (stageG_D2pos N) h
theorem inner_neg_ff {N : NF29 x} {v1 v2 v3 : ℝ} {i : Fin 9} (h : ff N v1 v2 v3 i < 0) :
    ⟪(s0x_fac29 N.facets).N i, Y N v1 v2 v3⟫ < 0 := by
  rw [inner_Y]; exact mul_neg_of_pos_of_neg (stageG_D2pos N) h

/-- **The arc, six ways.**  If the facets 023, 035, 124 are up and 1456, 234, 356 down at both ends `p, q` of the
arc on the edge-on facet 015 (weakly, one strict end each), then in a Nopert one of the six modes holds. -/
theorem arc_six (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t)
    {p1 p2 p3 q1 q2 q3 : ℝ} (F : ArcFacing a b h c e k s t p1 p2 p3 q1 q2 q3) :
    ⟪x 1, Y N p1 p2 p3⟫ ≤ ⟪x 4, Y N p1 p2 p3⟫ ∨ ⟪x 1, Y N q1 q2 q3⟫ ≤ ⟪x 4, Y N q1 q2 q3⟫ ∨
    ⟪x 3, Y N p1 p2 p3⟫ ≤ ⟪x 1, Y N p1 p2 p3⟫ ∨ ⟪x 3, Y N q1 q2 q3⟫ ≤ ⟪x 1, Y N q1 q2 q3⟫ ∨
    (⟪x 3, Y N p1 p2 p3⟫ ≤ ⟪x 5, Y N p1 p2 p3⟫ ∧ ⟪x 3, Y N q1 q2 q3⟫ ≤ ⟪x 5, Y N q1 q2 q3⟫) ∨
    (⟪x 5, Y N p1 p2 p3⟫ ≤ ⟪x 1, Y N p1 p2 p3⟫ ∧ ⟪x 5, Y N q1 q2 q3⟫ ≤ ⟪x 1, Y N q1 q2 q3⟫) := by
  obtain ⟨e1, e2, u2, u3, u4, d5, d6, d8⟩ := F
  by_contra hcon
  simp only [not_or, not_and_or, not_le] at hcon
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcon
  have key : ∀ i : Fin 9, ff N p1 p2 p3 i = ffp a b h c e k s t p1 p2 p3 i := ff_eq L p1 p2 p3
  have keyq : ∀ i : Fin 9, ff N q1 q2 q3 i = ffp a b h c e k s t q1 q2 q3 i := ff_eq L q1 q2 q3
  refine arc015_false N hN (Y N p1 p2 p3) (Y N q1 q2 q3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [inner_Y, key, e1, mul_zero]
  · rw [inner_Y, keyq, e2, mul_zero]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · obtain ⟨f, g, hh⟩ := u2
      refine ⟨?_, ?_, ?_⟩
      · rw [inner_Y, key]; exact mul_nonneg (stageG_D2pos N).le f
      · rw [inner_Y, keyq]; exact mul_nonneg (stageG_D2pos N).le g
      · rcases hh with hh | hh
        · exact Or.inl (by rw [inner_Y, key]; exact mul_pos (stageG_D2pos N) hh)
        · exact Or.inr (by rw [inner_Y, keyq]; exact mul_pos (stageG_D2pos N) hh)
    · obtain ⟨f, g, hh⟩ := u3
      refine ⟨?_, ?_, ?_⟩
      · rw [inner_Y, key]; exact mul_nonneg (stageG_D2pos N).le f
      · rw [inner_Y, keyq]; exact mul_nonneg (stageG_D2pos N).le g
      · rcases hh with hh | hh
        · exact Or.inl (by rw [inner_Y, key]; exact mul_pos (stageG_D2pos N) hh)
        · exact Or.inr (by rw [inner_Y, keyq]; exact mul_pos (stageG_D2pos N) hh)
    · obtain ⟨f, g, hh⟩ := u4
      refine ⟨?_, ?_, ?_⟩
      · rw [inner_Y, key]; exact mul_nonneg (stageG_D2pos N).le f
      · rw [inner_Y, keyq]; exact mul_nonneg (stageG_D2pos N).le g
      · rcases hh with hh | hh
        · exact Or.inl (by rw [inner_Y, key]; exact mul_pos (stageG_D2pos N) hh)
        · exact Or.inr (by rw [inner_Y, keyq]; exact mul_pos (stageG_D2pos N) hh)
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · obtain ⟨f, g, hh⟩ := d5
      refine ⟨?_, ?_, ?_⟩
      · rw [inner_Y, key]; exact mul_nonpos_of_nonneg_of_nonpos (stageG_D2pos N).le f
      · rw [inner_Y, keyq]; exact mul_nonpos_of_nonneg_of_nonpos (stageG_D2pos N).le g
      · rcases hh with hh | hh
        · exact Or.inl (by rw [inner_Y, key]; exact mul_neg_of_pos_of_neg (stageG_D2pos N) hh)
        · exact Or.inr (by rw [inner_Y, keyq]; exact mul_neg_of_pos_of_neg (stageG_D2pos N) hh)
    · obtain ⟨f, g, hh⟩ := d6
      refine ⟨?_, ?_, ?_⟩
      · rw [inner_Y, key]; exact mul_nonpos_of_nonneg_of_nonpos (stageG_D2pos N).le f
      · rw [inner_Y, keyq]; exact mul_nonpos_of_nonneg_of_nonpos (stageG_D2pos N).le g
      · rcases hh with hh | hh
        · exact Or.inl (by rw [inner_Y, key]; exact mul_neg_of_pos_of_neg (stageG_D2pos N) hh)
        · exact Or.inr (by rw [inner_Y, keyq]; exact mul_neg_of_pos_of_neg (stageG_D2pos N) hh)
    · obtain ⟨f, g, hh⟩ := d8
      refine ⟨?_, ?_, ?_⟩
      · rw [inner_Y, key]; exact mul_nonpos_of_nonneg_of_nonpos (stageG_D2pos N).le f
      · rw [inner_Y, keyq]; exact mul_nonpos_of_nonneg_of_nonpos (stageG_D2pos N).le g
      · rcases hh with hh | hh
        · exact Or.inl (by rw [inner_Y, key]; exact mul_neg_of_pos_of_neg (stageG_D2pos N) hh)
        · exact Or.inr (by rw [inner_Y, keyq]; exact mul_neg_of_pos_of_neg (stageG_D2pos N) hh)
  · exact ⟨c1.le, c2.le, Or.inl c1⟩
  · exact ⟨c3.le, c4.le, Or.inl c3⟩
  · intro h; rcases c5 with h' | h'
    · exact absurd h.1 (not_le.2 h')
    · exact absurd h.2 (not_le.2 h')
  · intro h; rcases c6 with h' | h'
    · exact absurd h.1 (not_le.2 h')
    · exact absurd h.2 (not_le.2 h')


/-! ### Part 2: the five views (row orientation: `v3 > 0` or `v3 = 0`, 012, 015, 023, 035 down at `Y`).
`vBE`: line 015/124, `vBI`: 015/356, `vDF`: 035/1456, `vBG`: 015/234, `vDG`: 035/234.  The arc ends are `P = -vBE`, `Q = -vBG`. -/

def vBE1 (a b h c e k s t : ℝ) : ℝ := (-a*k)
def vBE2 (a b h c e k s t : ℝ) : ℝ := (-e*h)
def vBE3 (a b h c e k s t : ℝ) : ℝ := (h*k)
def vBI1 (a b h c e k s t : ℝ) : ℝ := (-a*s)
def vBI2 (a b h c e k s t : ℝ) : ℝ := (-a*t + a - h*s)
def vBI3 (a b h c e k s t : ℝ) : ℝ := (h*s)
def vDF1 (a b h c e k s t : ℝ) : ℝ := (-a)
def vDF2 (a b h c e k s t : ℝ) : ℝ := (b + h - 1)
def vDF3 (a b h c e k s t : ℝ) : ℝ := (0)
def vBG1 (a b h c e k s t : ℝ) : ℝ := (-a*(c - k + 1))
def vBG2 (a b h c e k s t : ℝ) : ℝ := (-e*(a - h))
def vBG3 (a b h c e k s t : ℝ) : ℝ := (h*(c - k + 1))
def vDG1 (a b h c e k s t : ℝ) : ℝ := (-a*(c + e - k + 1))
def vDG2 (a b h c e k s t : ℝ) : ℝ := (-e*(a - b - h + 1))
def vDG3 (a b h c e k s t : ℝ) : ℝ := (a*e + b*c - b*k + b + c*h - c - h*k + h + k - 1)
noncomputable def YBE (N : NF29 x) (a b h c e k s t : ℝ) : ℝ³ := Y N (vBE1 a b h c e k s t) (vBE2 a b h c e k s t) (vBE3 a b h c e k s t)
noncomputable def YBI (N : NF29 x) (a b h c e k s t : ℝ) : ℝ³ := Y N (vBI1 a b h c e k s t) (vBI2 a b h c e k s t) (vBI3 a b h c e k s t)
noncomputable def YDF (N : NF29 x) (a b h c e k s t : ℝ) : ℝ³ := Y N (vDF1 a b h c e k s t) (vDF2 a b h c e k s t) (vDF3 a b h c e k s t)
noncomputable def YBG (N : NF29 x) (a b h c e k s t : ℝ) : ℝ³ := Y N (vBG1 a b h c e k s t) (vBG2 a b h c e k s t) (vBG3 a b h c e k s t)
noncomputable def YDG (N : NF29 x) (a b h c e k s t : ℝ) : ℝ³ := Y N (vDG1 a b h c e k s t) (vDG2 a b h c e k s t) (vDG3 a b h c e k s t)
noncomputable def YPend (N : NF29 x) (a b h c e k s t : ℝ) : ℝ³ := Y N (-vBE1 a b h c e k s t) (-vBE2 a b h c e k s t) (-vBE3 a b h c e k s t)
noncomputable def YQend (N : NF29 x) (a b h c e k s t : ℝ) : ℝ³ := Y N (-vBG1 a b h c e k s t) (-vBG2 a b h c e k s t) (-vBG3 a b h c e k s t)

theorem ArcFacing_PQ_edge (a b h c e k s t : ℝ) : ffp a b h c e k s t (-vBE1 a b h c e k s t) (-vBE2 a b h c e k s t) (-vBE3 a b h c e k s t) 1 = 0 ∧ ffp a b h c e k s t (-vBE1 a b h c e k s t) (-vBE2 a b h c e k s t) (-vBE3 a b h c e k s t) 4 = 0 ∧
    ffp a b h c e k s t (-vBG1 a b h c e k s t) (-vBG2 a b h c e k s t) (-vBG3 a b h c e k s t) 1 = 0 ∧ ffp a b h c e k s t (-vBG1 a b h c e k s t) (-vBG2 a b h c e k s t) (-vBG3 a b h c e k s t) 6 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ffp_1, ffp_4, ffp_6, vBE1, vBE2, vBE3, vBG1, vBG2, vBG3] <;> ring

/-- `Y_self` with `Y ≠ 0` from one nonzero facing. -/
theorem Y_selfG (N : NF29 x) {v1 v2 v3 : ℝ} (hne1 : ff N v1 v2 v3 1 ≠ 0) :
    0 < v1 * (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 4, Y N v1 v2 v3⟫) + v2 * (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 5, Y N v1 v2 v3⟫) +
      v3 * (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 3, Y N v1 v2 v3⟫) := by
  have hne : Y N v1 v2 v3 ≠ 0 := by
    intro h
    have h5 := inner_Y N v1 v2 v3 1
    rw [h, inner_zero_right] at h5
    exact hne1 ((mul_eq_zero.1 h5.symm).resolve_left (stageG_D2pos N).ne')
  have h1 : 0 < ⟪Y N v1 v2 v3, Y N v1 v2 v3⟫ := real_inner_self_pos.2 hne
  have h2 : ⟪Y N v1 v2 v3, Y N v1 v2 v3⟫ = -(v1 * (⟪x 4, Y N v1 v2 v3⟫ - ⟪x 1, Y N v1 v2 v3⟫) +
      v2 * (⟪x 5, Y N v1 v2 v3⟫ - ⟪x 1, Y N v1 v2 v3⟫) + v3 * (⟪x 3, Y N v1 v2 v3⟫ - ⟪x 1, Y N v1 v2 v3⟫)) := by
    conv_lhs => rw [show Y N v1 v2 v3 = -(v1 • (x 4 - x 1) + v2 • (x 5 - x 1) + v3 • (x 3 - x 1)) from rfl,
      inner_neg_left, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      inner_sub_left, inner_sub_left, inner_sub_left]
    rfl
  linarith

/-- `rows1235` also at a view with `v3 = 0` (facet 1456 edge-on, turned up by the tilt `w`). -/
theorem rows1235G (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) {v1 v2 v3 : ℝ} (w : ℝ³)
    (h3 : 0 ≤ v3) (hne1 : ff N v1 v2 v3 1 ≠ 0) (f5 : Up N v1 v2 v3 w 5) (f0 : Dn N v1 v2 v3 w 0) (f1 : Dn N v1 v2 v3 w 1) (f2 : Dn N v1 v2 v3 w 2) (f3 : Dn N v1 v2 v3 w 3)
    (f4 : Up N v1 v2 v3 w 4) (f6 : Up N v1 v2 v3 w 6) (f7 : Up N v1 v2 v3 w 7) (f8 : Up N v1 v2 v3 w 8) :
    ⟪x 2, Y N v1 v2 v3⟫ ≤ ⟪x 1, Y N v1 v2 v3⟫ ∧ ⟪x 2, Y N v1 v2 v3⟫ ≤ ⟪x 3, Y N v1 v2 v3⟫ ∧
    ⟪x 5, Y N v1 v2 v3⟫ ≤ ⟪x 1, Y N v1 v2 v3⟫ ∧ ⟪x 5, Y N v1 v2 v3⟫ ≤ ⟪x 3, Y N v1 v2 v3⟫ := by
  have hQ := Y_selfG N (v1 := v1) (v2 := v2) (v3 := v3) hne1
  have g0 := f0.nonpos; have g1 := f1.nonpos; have g2 := f2.nonpos; have g4 := f4.nonneg
  rw [ff_0] at g0; rw [ff_1] at g1; rw [ff_2] at g2; rw [ff_4] at g4
  have ha := N.ha0; have hh := N.hh0; have hk := N.hh2; have he := N.hb2
  have hv1 : v1 ≤ 0 := by
    by_contra hn; push Not at hn; nlinarith [mul_pos hn hh, mul_nonneg h3 (neg_pos.2 ha).le]
  have hcc : 0 < -N.a2 := neg_pos.2 ha2
  -- weights of x2, x5, x3 in `c v`
  obtain ⟨w5, w3, ws⟩ := weights1235 (A := -v1) (B := -N.a2 * v2 + N.b2 * v1) (C := -N.a2 * v3 + N.h2 * v1) (e := -N.b2)
    (k := N.h2) (K := N.h0 * N.a2 - N.h2 * N.a0) (M := N.a0 * N.b2 - N.a2 * N.b0) (J := N.h2 * N.b0 - N.h0 * N.b2)
    (c := -N.a2) (g5 := N.a2 * (1 - N.h0) - N.a0 * (1 - N.h2)) hk (neg_pos.2 he) N.hF5 hcc N.hF4 N.hDG5 (by ring)
    (by nlinarith [mul_nonneg hcc.le (neg_nonneg.2 g0)]) (by nlinarith [mul_nonneg hcc.le g4])
    (by nlinarith [mul_nonneg hcc.le (neg_nonneg.2 g2)])
  have hr : x 2 - x 1 = N.a2 • (x 4 - x 1) + N.b2 • (x 5 - x 1) + N.h2 • (x 3 - x 1) := by nf29_vec N
  have hz := congrArg (fun y => ⟪y, Y N v1 v2 v3⟫) hr
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at hz
  have hc := crossQuad (z2 := ⟪x 1, Y N v1 v2 v3⟫ - ⟪x 2, Y N v1 v2 v3⟫) (z5 := ⟪x 1, Y N v1 v2 v3⟫ - ⟪x 5, Y N v1 v2 v3⟫)
    (z3 := ⟪x 1, Y N v1 v2 v3⟫ - ⟪x 3, Y N v1 v2 v3⟫) (neg_nonneg.2 hv1) w5 w3 ws
    (by
      have h := mul_pos hcc hQ
      have e : -v1 * (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 2, Y N v1 v2 v3⟫) + (-N.a2 * v2 + N.b2 * v1) *
          (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 5, Y N v1 v2 v3⟫) + (-N.a2 * v3 + N.h2 * v1) *
          (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 3, Y N v1 v2 v3⟫) = -N.a2 * (v1 * (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 4, Y N v1 v2 v3⟫) +
          v2 * (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 5, Y N v1 v2 v3⟫) + v3 * (⟪x 1, Y N v1 v2 v3⟫ - ⟪x 3, Y N v1 v2 v3⟫)) := by
        linear_combination v1 * hz
      rw [e]; exact h)
  by_contra hcon
  refine hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj (lexAny_quad N cyc1235_inj cyc1235_ud (Y N v1 v2 v3) w ?_ ?_ ?_ ?_))
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact f4.lex
    · exact f5.lex
    · exact f6.lex
    · exact f7.lex
    · exact f8.lex
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    exacts [f0.lex, f1.lex, f2.lex, f3.lex]
  · show ¬ (⟪x 2, Y N v1 v2 v3⟫ ≤ ⟪x 1, Y N v1 v2 v3⟫ ∧ ⟪x 2, Y N v1 v2 v3⟫ ≤ ⟪x 3, Y N v1 v2 v3⟫ ∧
      ⟪x 5, Y N v1 v2 v3⟫ ≤ ⟪x 1, Y N v1 v2 v3⟫ ∧ ⟪x 5, Y N v1 v2 v3⟫ ≤ ⟪x 3, Y N v1 v2 v3⟫)
    exact hcon
  · show ¬ (⟪x 1, Y N v1 v2 v3⟫ ≤ ⟪x 2, Y N v1 v2 v3⟫ ∧ ⟪x 1, Y N v1 v2 v3⟫ ≤ ⟪x 5, Y N v1 v2 v3⟫ ∧
      ⟪x 3, Y N v1 v2 v3⟫ ≤ ⟪x 2, Y N v1 v2 v3⟫ ∧ ⟪x 3, Y N v1 v2 v3⟫ ≤ ⟪x 5, Y N v1 v2 v3⟫)
    rintro ⟨a1, a2, a3, a4⟩
    exact hc ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Rows at the view BE** (rim 1235).  Edge-on facets (1, 4) are handled by the tilt `w = (x 2 - x 0)`; the others are given as explicit
polynomials. -/
theorem rows_BE (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (h3 : 0 < vBE3 a b h c e k s t) 
    (f0 : dnF (ffp a b h c e k s t (vBE1 a b h c e k s t) (vBE2 a b h c e k s t) (vBE3 a b h c e k s t) 0) (tl N (x 2 - x 0) 0))
    (f2 : dnF (ffp a b h c e k s t (vBE1 a b h c e k s t) (vBE2 a b h c e k s t) (vBE3 a b h c e k s t) 2) (tl N (x 2 - x 0) 2))
    (f3 : dnF (ffp a b h c e k s t (vBE1 a b h c e k s t) (vBE2 a b h c e k s t) (vBE3 a b h c e k s t) 3) (tl N (x 2 - x 0) 3))
    (f6 : upF (ffp a b h c e k s t (vBE1 a b h c e k s t) (vBE2 a b h c e k s t) (vBE3 a b h c e k s t) 6) (tl N (x 2 - x 0) 6))
    (f7 : upF (ffp a b h c e k s t (vBE1 a b h c e k s t) (vBE2 a b h c e k s t) (vBE3 a b h c e k s t) 7) (tl N (x 2 - x 0) 7))
    (f8 : upF (ffp a b h c e k s t (vBE1 a b h c e k s t) (vBE2 a b h c e k s t) (vBE3 a b h c e k s t) 8) (tl N (x 2 - x 0) 8)) :
    ⟪x 2, YBE N a b h c e k s t⟫ ≤ ⟪x 1, YBE N a b h c e k s t⟫ ∧ ⟪x 2, YBE N a b h c e k s t⟫ ≤ ⟪x 3, YBE N a b h c e k s t⟫ ∧ ⟪x 5, YBE N a b h c e k s t⟫ ≤ ⟪x 1, YBE N a b h c e k s t⟫ ∧ ⟪x 5, YBE N a b h c e k s t⟫ ≤ ⟪x 3, YBE N a b h c e k s t⟫ := by
  have e1 : ff N (vBE1 a b h c e k s t) (vBE2 a b h c e k s t) (vBE3 a b h c e k s t) 1 = 0 := by
    rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vBE1, vBE2, vBE3] <;> ring
  have t1 : tl N (x 2 - x 0) 1 < 0 := facet_lt (by decide) (by decide)
  have e4 : ff N (vBE1 a b h c e k s t) (vBE2 a b h c e k s t) (vBE3 a b h c e k s t) 4 = 0 := by
    rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vBE1, vBE2, vBE3] <;> ring
  have t4 : 0 < tl N (x 2 - x 0) 4 := facet_gt (by decide) (by decide)
  exact rows1235 N hN ha2 (v1 := vBE1 a b h c e k s t) (v2 := vBE2 a b h c e k s t) (v3 := vBE3 a b h c e k s t) (x 2 - x 0) h3
    (Dn_of_p L f0) (Dn_edge e1 t1) (Dn_of_p L f2) (Dn_of_p L f3) (Up_edge e4 t4) (Up_of_p L f6) (Up_of_p L f7) (Up_of_p L f8)

/-- **Rows at the view BI** (rim 1235).  Edge-on facets (1, 8) are handled by the tilt `w = (x 6 - x 1)`; the others are given as explicit
polynomials. -/
theorem rows_BI (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (h3 : 0 < vBI3 a b h c e k s t) 
    (f0 : dnF (ffp a b h c e k s t (vBI1 a b h c e k s t) (vBI2 a b h c e k s t) (vBI3 a b h c e k s t) 0) (tl N (x 6 - x 1) 0))
    (f2 : dnF (ffp a b h c e k s t (vBI1 a b h c e k s t) (vBI2 a b h c e k s t) (vBI3 a b h c e k s t) 2) (tl N (x 6 - x 1) 2))
    (f3 : dnF (ffp a b h c e k s t (vBI1 a b h c e k s t) (vBI2 a b h c e k s t) (vBI3 a b h c e k s t) 3) (tl N (x 6 - x 1) 3))
    (f4 : upF (ffp a b h c e k s t (vBI1 a b h c e k s t) (vBI2 a b h c e k s t) (vBI3 a b h c e k s t) 4) (tl N (x 6 - x 1) 4))
    (f6 : upF (ffp a b h c e k s t (vBI1 a b h c e k s t) (vBI2 a b h c e k s t) (vBI3 a b h c e k s t) 6) (tl N (x 6 - x 1) 6))
    (f7 : upF (ffp a b h c e k s t (vBI1 a b h c e k s t) (vBI2 a b h c e k s t) (vBI3 a b h c e k s t) 7) (tl N (x 6 - x 1) 7)) :
    ⟪x 2, YBI N a b h c e k s t⟫ ≤ ⟪x 1, YBI N a b h c e k s t⟫ ∧ ⟪x 2, YBI N a b h c e k s t⟫ ≤ ⟪x 3, YBI N a b h c e k s t⟫ ∧ ⟪x 5, YBI N a b h c e k s t⟫ ≤ ⟪x 1, YBI N a b h c e k s t⟫ ∧ ⟪x 5, YBI N a b h c e k s t⟫ ≤ ⟪x 3, YBI N a b h c e k s t⟫ := by
  have e1 : ff N (vBI1 a b h c e k s t) (vBI2 a b h c e k s t) (vBI3 a b h c e k s t) 1 = 0 := by
    rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vBI1, vBI2, vBI3] <;> ring
  have t1 : tl N (x 6 - x 1) 1 < 0 := facet_lt (by decide) (by decide)
  have e8 : ff N (vBI1 a b h c e k s t) (vBI2 a b h c e k s t) (vBI3 a b h c e k s t) 8 = 0 := by
    rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vBI1, vBI2, vBI3] <;> ring
  have t8 : 0 < tl N (x 6 - x 1) 8 := facet_gt (by decide) (by decide)
  exact rows1235 N hN ha2 (v1 := vBI1 a b h c e k s t) (v2 := vBI2 a b h c e k s t) (v3 := vBI3 a b h c e k s t) (x 6 - x 1) h3
    (Dn_of_p L f0) (Dn_edge e1 t1) (Dn_of_p L f2) (Dn_of_p L f3) (Up_of_p L f4) (Up_of_p L f6) (Up_of_p L f7) (Up_edge e8 t8)

/-- **Rows at the view DF** (rim 1235).  Edge-on facets (3, 5) are handled by the tilt `w = (x 1 - x 0)`; the others are given as explicit
polynomials. -/
theorem rows_DF (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) 
    (f0 : dnF (ffp a b h c e k s t (vDF1 a b h c e k s t) (vDF2 a b h c e k s t) (vDF3 a b h c e k s t) 0) (tl N (x 1 - x 0) 0))
    (f1 : dnF (ffp a b h c e k s t (vDF1 a b h c e k s t) (vDF2 a b h c e k s t) (vDF3 a b h c e k s t) 1) (tl N (x 1 - x 0) 1))
    (f2 : dnF (ffp a b h c e k s t (vDF1 a b h c e k s t) (vDF2 a b h c e k s t) (vDF3 a b h c e k s t) 2) (tl N (x 1 - x 0) 2))
    (f4 : upF (ffp a b h c e k s t (vDF1 a b h c e k s t) (vDF2 a b h c e k s t) (vDF3 a b h c e k s t) 4) (tl N (x 1 - x 0) 4))
    (f6 : upF (ffp a b h c e k s t (vDF1 a b h c e k s t) (vDF2 a b h c e k s t) (vDF3 a b h c e k s t) 6) (tl N (x 1 - x 0) 6))
    (f7 : upF (ffp a b h c e k s t (vDF1 a b h c e k s t) (vDF2 a b h c e k s t) (vDF3 a b h c e k s t) 7) (tl N (x 1 - x 0) 7))
    (f8 : upF (ffp a b h c e k s t (vDF1 a b h c e k s t) (vDF2 a b h c e k s t) (vDF3 a b h c e k s t) 8) (tl N (x 1 - x 0) 8)) :
    ⟪x 2, YDF N a b h c e k s t⟫ ≤ ⟪x 1, YDF N a b h c e k s t⟫ ∧ ⟪x 2, YDF N a b h c e k s t⟫ ≤ ⟪x 3, YDF N a b h c e k s t⟫ ∧ ⟪x 5, YDF N a b h c e k s t⟫ ≤ ⟪x 1, YDF N a b h c e k s t⟫ ∧ ⟪x 5, YDF N a b h c e k s t⟫ ≤ ⟪x 3, YDF N a b h c e k s t⟫ := by
  have e3 : ff N (vDF1 a b h c e k s t) (vDF2 a b h c e k s t) (vDF3 a b h c e k s t) 3 = 0 := by
    rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vDF1, vDF2, vDF3] <;> ring
  have t3 : tl N (x 1 - x 0) 3 < 0 := facet_lt (by decide) (by decide)
  have e5 : ff N (vDF1 a b h c e k s t) (vDF2 a b h c e k s t) (vDF3 a b h c e k s t) 5 = 0 := by
    rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vDF1, vDF2, vDF3] <;> ring
  have t5 : 0 < tl N (x 1 - x 0) 5 := facet_gt (by decide) (by decide)
  have hne : ff N (vDF1 a b h c e k s t) (vDF2 a b h c e k s t) (vDF3 a b h c e k s t) 1 ≠ 0 := by
    intro hz
    rw [ff_eq L] at hz; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vDF1, vDF2, vDF3] at hz
    have : 0 < a * h := by rw [L.ha, L.hh]; exact mul_pos (neg_pos.2 N.ha0) N.hh0
    nlinarith [this]
  have h3 : 0 ≤ vDF3 a b h c e k s t := le_of_eq (by simp only [vDF3])
  have e5 : ff N (vDF1 a b h c e k s t) (vDF2 a b h c e k s t) (vDF3 a b h c e k s t) 5 = 0 := by rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vDF1, vDF2, vDF3] <;> ring
  exact rows1235G N hN ha2 (v1 := vDF1 a b h c e k s t) (v2 := vDF2 a b h c e k s t) (v3 := vDF3 a b h c e k s t) (x 1 - x 0) h3 hne (Up_edge e5 t5)
    (Dn_of_p L f0) (Dn_of_p L f1) (Dn_of_p L f2) (Dn_edge e3 t3) (Up_of_p L f4) (Up_of_p L f6) (Up_of_p L f7) (Up_of_p L f8)

/-- **Rows at the view BG** (rim 1435).  Edge-on facets (1, 6) are handled by the tilt `w = w`; the others are given as explicit
polynomials. -/
theorem rows_BG (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (w : ℝ³) (t1 : tl N w 1 < 0) (t6 : tl N w 6 < 0) (h3 : 0 < vBG3 a b h c e k s t) 
    (f0 : dnF (ffp a b h c e k s t (vBG1 a b h c e k s t) (vBG2 a b h c e k s t) (vBG3 a b h c e k s t) 0) (tl N w 0))
    (f2 : dnF (ffp a b h c e k s t (vBG1 a b h c e k s t) (vBG2 a b h c e k s t) (vBG3 a b h c e k s t) 2) (tl N w 2))
    (f3 : dnF (ffp a b h c e k s t (vBG1 a b h c e k s t) (vBG2 a b h c e k s t) (vBG3 a b h c e k s t) 3) (tl N w 3))
    (f4 : dnF (ffp a b h c e k s t (vBG1 a b h c e k s t) (vBG2 a b h c e k s t) (vBG3 a b h c e k s t) 4) (tl N w 4))
    (f7 : upF (ffp a b h c e k s t (vBG1 a b h c e k s t) (vBG2 a b h c e k s t) (vBG3 a b h c e k s t) 7) (tl N w 7))
    (f8 : upF (ffp a b h c e k s t (vBG1 a b h c e k s t) (vBG2 a b h c e k s t) (vBG3 a b h c e k s t) 8) (tl N w 8)) :
    ⟪x 1, YBG N a b h c e k s t⟫ ≤ ⟪x 4, YBG N a b h c e k s t⟫ ∧ ⟪x 1, YBG N a b h c e k s t⟫ ≤ ⟪x 5, YBG N a b h c e k s t⟫ ∧ ⟪x 3, YBG N a b h c e k s t⟫ ≤ ⟪x 4, YBG N a b h c e k s t⟫ ∧ ⟪x 3, YBG N a b h c e k s t⟫ ≤ ⟪x 5, YBG N a b h c e k s t⟫ := by
  have e1 : ff N (vBG1 a b h c e k s t) (vBG2 a b h c e k s t) (vBG3 a b h c e k s t) 1 = 0 := by
    rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vBG1, vBG2, vBG3] <;> ring
  have e6 : ff N (vBG1 a b h c e k s t) (vBG2 a b h c e k s t) (vBG3 a b h c e k s t) 6 = 0 := by
    rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vBG1, vBG2, vBG3] <;> ring
  exact rows1435 N hN (v1 := vBG1 a b h c e k s t) (v2 := vBG2 a b h c e k s t) (v3 := vBG3 a b h c e k s t) w h3
    (Dn_of_p L f0) (Dn_edge e1 t1) (Dn_of_p L f2) (Dn_of_p L f3) (Dn_of_p L f4) (Dn_edge e6 t6) (Up_of_p L f7) (Up_of_p L f8)

/-- **Rows at the view DG** (rim 1435).  Edge-on facets (3, 6) are handled by the tilt `w = (x 1 - x 3)`; the others are given as explicit
polynomials. -/
theorem rows_DG (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (h3 : 0 < vDG3 a b h c e k s t) 
    (f0 : dnF (ffp a b h c e k s t (vDG1 a b h c e k s t) (vDG2 a b h c e k s t) (vDG3 a b h c e k s t) 0) (tl N (x 1 - x 3) 0))
    (f1 : dnF (ffp a b h c e k s t (vDG1 a b h c e k s t) (vDG2 a b h c e k s t) (vDG3 a b h c e k s t) 1) (tl N (x 1 - x 3) 1))
    (f2 : dnF (ffp a b h c e k s t (vDG1 a b h c e k s t) (vDG2 a b h c e k s t) (vDG3 a b h c e k s t) 2) (tl N (x 1 - x 3) 2))
    (f4 : dnF (ffp a b h c e k s t (vDG1 a b h c e k s t) (vDG2 a b h c e k s t) (vDG3 a b h c e k s t) 4) (tl N (x 1 - x 3) 4))
    (f7 : upF (ffp a b h c e k s t (vDG1 a b h c e k s t) (vDG2 a b h c e k s t) (vDG3 a b h c e k s t) 7) (tl N (x 1 - x 3) 7))
    (f8 : upF (ffp a b h c e k s t (vDG1 a b h c e k s t) (vDG2 a b h c e k s t) (vDG3 a b h c e k s t) 8) (tl N (x 1 - x 3) 8)) :
    ⟪x 1, YDG N a b h c e k s t⟫ ≤ ⟪x 4, YDG N a b h c e k s t⟫ ∧ ⟪x 1, YDG N a b h c e k s t⟫ ≤ ⟪x 5, YDG N a b h c e k s t⟫ ∧ ⟪x 3, YDG N a b h c e k s t⟫ ≤ ⟪x 4, YDG N a b h c e k s t⟫ ∧ ⟪x 3, YDG N a b h c e k s t⟫ ≤ ⟪x 5, YDG N a b h c e k s t⟫ := by
  have e3 : ff N (vDG1 a b h c e k s t) (vDG2 a b h c e k s t) (vDG3 a b h c e k s t) 3 = 0 := by
    rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vDG1, vDG2, vDG3] <;> ring
  have t3 : tl N (x 1 - x 3) 3 < 0 := facet_lt (by decide) (by decide)
  have e6 : ff N (vDG1 a b h c e k s t) (vDG2 a b h c e k s t) (vDG3 a b h c e k s t) 6 = 0 := by
    rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vDG1, vDG2, vDG3] <;> ring
  have t6 : tl N (x 1 - x 3) 6 < 0 := facet_lt (by decide) (by decide)
  exact rows1435 N hN (v1 := vDG1 a b h c e k s t) (v2 := vDG2 a b h c e k s t) (v3 := vDG3 a b h c e k s t) (x 1 - x 3) h3
    (Dn_of_p L f0) (Dn_of_p L f1) (Dn_of_p L f2) (Dn_edge e3 t3) (Dn_of_p L f4) (Dn_edge e6 t6) (Up_of_p L f7) (Up_of_p L f8)

/-! ### Part 3: rows and modes as linear forms in `UU, BB, CC, UB, UC, BC` (row_frame) -/

/-- Row `z2 ≤ z1` at the view DF, as a linear form. -/
theorem form_DF_21 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 2, YDF N a b h c e k s t⟫ ≤ ⟪x 1, YDF N a b h c e k s t⟫) :
    lfrm (-k*(s + t - 1)) (c*t - c - e*s + k*s) (-c*t + e*s - e + k*t)
      (0) (-a*t + a - b*s - h*s + s) (a*t + b*s - b + h*s - h - s + 1) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (-k*(s + t - 1))) (β := (c*t - c - e*s + k*s)) (γ := (-c*t + e*s - e + k*t)) (u := (0)) (q := (-a*t + a - b*s - h*s + s)) (r := (a*t + b*s - b + h*s - h - s + 1))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vDF1, vDF2, vDF3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Row `z1 ≤ z5` at the view DG, as a linear form. -/
theorem form_DG_15 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 1, YDG N a b h c e k s t⟫ ≤ ⟪x 5, YDG N a b h c e k s t⟫) :
    lfrm (0) (-s) (s - 1)
      ((s + t - 1)*(a*e + b*c - b*k + b + c*h - c - h*k + h + k - 1)) (-(c + e - k + 1)*(a*t - a + b*s + h*s - s)) (-(a - b - h + 1)*(-c*t + e*s - e + k*t - t)) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (0)) (β := (-s)) (γ := (s - 1)) (u := ((s + t - 1)*(a*e + b*c - b*k + b + c*h - c - h*k + h + k - 1))) (q := (-(c + e - k + 1)*(a*t - a + b*s + h*s - s))) (r := (-(a - b - h + 1)*(-c*t + e*s - e + k*t - t)))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vDG1, vDG2, vDG3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Row `z2 ≤ z3` at the view BI, as a linear form. -/
theorem form_BI_23 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 2, YBI N a b h c e k s t⟫ ≤ ⟪x 3, YBI N a b h c e k s t⟫) :
    lfrm (-(k - 1)*(s + t - 1)) (c*t - c - e*s + k*s - s) (-c*t + e*s - e + k*t - t)
      (h*s*(s + t - 1)) (0) (-(-a + h*s)*(s + t - 1)) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (-(k - 1)*(s + t - 1))) (β := (c*t - c - e*s + k*s - s)) (γ := (-c*t + e*s - e + k*t - t)) (u := (h*s*(s + t - 1))) (q := (0)) (r := (-(-a + h*s)*(s + t - 1)))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vBI1, vBI2, vBI3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Row `z5 ≤ z3` at the view BE, as a linear form. -/
theorem form_BE_53 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 5, YBE N a b h c e k s t⟫ ≤ ⟪x 3, YBE N a b h c e k s t⟫) :
    lfrm (s + t - 1) (0) (-s - t + 1)
      (h*k*(s + t - 1)) (-a*k*t + a*k + e*h*s - h*k*s) (a*k*t - e*h*s + e*h - h*k*t) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (s + t - 1)) (β := (0)) (γ := (-s - t + 1)) (u := (h*k*(s + t - 1))) (q := (-a*k*t + a*k + e*h*s - h*k*s)) (r := (a*k*t - e*h*s + e*h - h*k*t))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vBE1, vBE2, vBE3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Row `z3 ≤ z4` at the view DG, as a linear form. -/
theorem form_DG_34 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 3, YDG N a b h c e k s t⟫ ≤ ⟪x 4, YDG N a b h c e k s t⟫) :
    lfrm (-s - t + 1) (s + t - 1) (0)
      ((s + t - 1)*(a*e + b*c - b*k + b + c*h - c - h*k + h + k - 1)) (-(c + e - k + 1)*(a*t - a + b*s + h*s - s)) (-(a - b - h + 1)*(-c*t + e*s - e + k*t - t)) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (-s - t + 1)) (β := (s + t - 1)) (γ := (0)) (u := ((s + t - 1)*(a*e + b*c - b*k + b + c*h - c - h*k + h + k - 1))) (q := (-(c + e - k + 1)*(a*t - a + b*s + h*s - s))) (r := (-(a - b - h + 1)*(-c*t + e*s - e + k*t - t)))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vDG1, vDG2, vDG3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Row `z3 ≤ z5` at the view DG, as a linear form. -/
theorem form_DG_35 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 3, YDG N a b h c e k s t⟫ ≤ ⟪x 5, YDG N a b h c e k s t⟫) :
    lfrm (-s - t + 1) (0) (s + t - 1)
      ((s + t - 1)*(a*e + b*c - b*k + b + c*h - c - h*k + h + k - 1)) (-(c + e - k + 1)*(a*t - a + b*s + h*s - s)) (-(a - b - h + 1)*(-c*t + e*s - e + k*t - t)) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (-s - t + 1)) (β := (0)) (γ := (s + t - 1)) (u := ((s + t - 1)*(a*e + b*c - b*k + b + c*h - c - h*k + h + k - 1))) (q := (-(c + e - k + 1)*(a*t - a + b*s + h*s - s))) (r := (-(a - b - h + 1)*(-c*t + e*s - e + k*t - t)))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vDG1, vDG2, vDG3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Row `z1 ≤ z5` at the view BG, as a linear form. -/
theorem form_BG_15 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 1, YBG N a b h c e k s t⟫ ≤ ⟪x 5, YBG N a b h c e k s t⟫) :
    lfrm (0) (-s) (s - 1)
      (h*(c - k + 1)*(s + t - 1)) (-a*c*t + a*c + a*e*s + a*k*t - a*k - a*t + a - c*h*s - e*h*s + h*k*s - h*s) (-(a - h)*(-c*t + e*s - e + k*t - t)) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (0)) (β := (-s)) (γ := (s - 1)) (u := (h*(c - k + 1)*(s + t - 1))) (q := (-a*c*t + a*c + a*e*s + a*k*t - a*k - a*t + a - c*h*s - e*h*s + h*k*s - h*s)) (r := (-(a - h)*(-c*t + e*s - e + k*t - t)))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vBG1, vBG2, vBG3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Mode `z1 ≤ z4` at the arc end P, as a linear form. -/
theorem mode_P_14 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 1, YPend N a b h c e k s t⟫ ≤ ⟪x 4, YPend N a b h c e k s t⟫) :
    lfrm (0) (t - 1) (-t)
      (-h*k*(s + t - 1)) (a*k*t - a*k - e*h*s + h*k*s) (-a*k*t + e*h*s - e*h + h*k*t) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (0)) (β := (t - 1)) (γ := (-t)) (u := (-h*k*(s + t - 1))) (q := (a*k*t - a*k - e*h*s + h*k*s)) (r := (-a*k*t + e*h*s - e*h + h*k*t))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vBE1, vBE2, vBE3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Mode `z1 ≤ z4` at the arc end Q, as a linear form. -/
theorem mode_Q_14 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 1, YQend N a b h c e k s t⟫ ≤ ⟪x 4, YQend N a b h c e k s t⟫) :
    lfrm (0) (t - 1) (-t)
      (-h*(c - k + 1)*(s + t - 1)) (a*c*t - a*c - a*e*s - a*k*t + a*k + a*t - a + c*h*s + e*h*s - h*k*s + h*s) ((a - h)*(-c*t + e*s - e + k*t - t)) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (0)) (β := (t - 1)) (γ := (-t)) (u := (-h*(c - k + 1)*(s + t - 1))) (q := (a*c*t - a*c - a*e*s - a*k*t + a*k + a*t - a + c*h*s + e*h*s - h*k*s + h*s)) (r := ((a - h)*(-c*t + e*s - e + k*t - t)))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vBG1, vBG2, vBG3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Mode `z3 ≤ z1` at the arc end P, as a linear form. -/
theorem mode_P_31 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 3, YPend N a b h c e k s t⟫ ≤ ⟪x 1, YPend N a b h c e k s t⟫) :
    lfrm (-s - t + 1) (s) (t)
      (-h*k*(s + t - 1)) (a*k*t - a*k - e*h*s + h*k*s) (-a*k*t + e*h*s - e*h + h*k*t) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (-s - t + 1)) (β := (s)) (γ := (t)) (u := (-h*k*(s + t - 1))) (q := (a*k*t - a*k - e*h*s + h*k*s)) (r := (-a*k*t + e*h*s - e*h + h*k*t))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vBE1, vBE2, vBE3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Mode `z3 ≤ z1` at the arc end Q, as a linear form. -/
theorem mode_Q_31 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 3, YQend N a b h c e k s t⟫ ≤ ⟪x 1, YQend N a b h c e k s t⟫) :
    lfrm (-s - t + 1) (s) (t)
      (-h*(c - k + 1)*(s + t - 1)) (a*c*t - a*c - a*e*s - a*k*t + a*k + a*t - a + c*h*s + e*h*s - h*k*s + h*s) ((a - h)*(-c*t + e*s - e + k*t - t)) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (-s - t + 1)) (β := (s)) (γ := (t)) (u := (-h*(c - k + 1)*(s + t - 1))) (q := (a*c*t - a*c - a*e*s - a*k*t + a*k + a*t - a + c*h*s + e*h*s - h*k*s + h*s)) (r := ((a - h)*(-c*t + e*s - e + k*t - t)))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vBG1, vBG2, vBG3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Mode `z3 ≤ z5` at the arc end P, as a linear form. -/
theorem mode_P_35 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 3, YPend N a b h c e k s t⟫ ≤ ⟪x 5, YPend N a b h c e k s t⟫) :
    lfrm (-s - t + 1) (0) (s + t - 1)
      (-h*k*(s + t - 1)) (a*k*t - a*k - e*h*s + h*k*s) (-a*k*t + e*h*s - e*h + h*k*t) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (-s - t + 1)) (β := (0)) (γ := (s + t - 1)) (u := (-h*k*(s + t - 1))) (q := (a*k*t - a*k - e*h*s + h*k*s)) (r := (-a*k*t + e*h*s - e*h + h*k*t))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vBE1, vBE2, vBE3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Mode `z3 ≤ z5` at the arc end Q, as a linear form. -/
theorem mode_Q_35 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 3, YQend N a b h c e k s t⟫ ≤ ⟪x 5, YQend N a b h c e k s t⟫) :
    lfrm (-s - t + 1) (0) (s + t - 1)
      (-h*(c - k + 1)*(s + t - 1)) (a*c*t - a*c - a*e*s - a*k*t + a*k + a*t - a + c*h*s + e*h*s - h*k*s + h*s) ((a - h)*(-c*t + e*s - e + k*t - t)) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (-s - t + 1)) (β := (0)) (γ := (s + t - 1)) (u := (-h*(c - k + 1)*(s + t - 1))) (q := (a*c*t - a*c - a*e*s - a*k*t + a*k + a*t - a + c*h*s + e*h*s - h*k*s + h*s)) (r := ((a - h)*(-c*t + e*s - e + k*t - t)))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vBG1, vBG2, vBG3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Mode `z5 ≤ z1` at the arc end P, as a linear form. -/
theorem mode_P_51 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 5, YPend N a b h c e k s t⟫ ≤ ⟪x 1, YPend N a b h c e k s t⟫) :
    lfrm (0) (s) (1 - s)
      (-h*k*(s + t - 1)) (a*k*t - a*k - e*h*s + h*k*s) (-a*k*t + e*h*s - e*h + h*k*t) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (0)) (β := (s)) (γ := (1 - s)) (u := (-h*k*(s + t - 1))) (q := (a*k*t - a*k - e*h*s + h*k*s)) (r := (-a*k*t + e*h*s - e*h + h*k*t))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vBE1, vBE2, vBE3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Mode `z5 ≤ z1` at the arc end Q, as a linear form. -/
theorem mode_Q_51 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 5, YQend N a b h c e k s t⟫ ≤ ⟪x 1, YQend N a b h c e k s t⟫) :
    lfrm (0) (s) (1 - s)
      (-h*(c - k + 1)*(s + t - 1)) (a*c*t - a*c - a*e*s - a*k*t + a*k + a*t - a + c*h*s + e*h*s - h*k*s + h*s) ((a - h)*(-c*t + e*s - e + k*t - t)) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (0)) (β := (s)) (γ := (1 - s)) (u := (-h*(c - k + 1)*(s + t - 1))) (q := (a*c*t - a*c - a*e*s - a*k*t + a*k + a*t - a + c*h*s + e*h*s - h*k*s + h*s)) (r := ((a - h)*(-c*t + e*s - e + k*t - t)))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vBG1, vBG2, vBG3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-! ### Satisfiability on a real shape (rounded second line of `t29G4/F.txt`) -/

theorem sat_arc6 : ∃ a0 b0 h0 a2 b2 h2 s t : ℝ, NFShape h0 h2 a0 b2 a2 b0 s t ∧ a2 < 0 ∧
    ArcFacing (-a0) b0 h0 (-a2) (-b2) h2 s t (-vBE1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (-vBE2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (-vBE3 (-a0) b0 h0 (-a2) (-b2) h2 s t) (-vBG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (-vBG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (-vBG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) := by
  refine ⟨-1033/200, 143/200, 74/125, -1883/500, -13/100, 122/125, 453/125, 1/5, ?_, ?_, ?_⟩
  · unfold NFShape; norm_num
  · norm_num
  · simp only [ArcFacing, upw, dnw, ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vBE1, vBE2, vBE3, vBI1, vBI2, vBI3, vDF1, vDF2, vDF3, vBG1, vBG2, vBG3, vDG1, vDG2, vDG3]
    norm_num

theorem sat_rows : ∃ a0 b0 h0 a2 b2 h2 s t : ℝ, NFShape h0 h2 a0 b2 a2 b0 s t ∧ a2 < 0 ∧
    (0 < vBE3 (-a0) b0 h0 (-a2) (-b2) h2 s t) ∧
    ((ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBE1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBE2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBE3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 0) < 0) ∧
    ((ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBE1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBE2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBE3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 2) < 0) ∧
    ((ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBE1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBE2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBE3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 3) < 0) ∧
    (0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBE1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBE2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBE3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 6)) ∧
    (0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBE1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBE2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBE3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 7)) ∧
    (0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBE1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBE2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBE3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 8)) ∧
    (0 < vBI3 (-a0) b0 h0 (-a2) (-b2) h2 s t) ∧
    ((ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBI1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBI2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBI3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 0) < 0) ∧
    ((ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBI1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBI2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBI3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 2) < 0) ∧
    ((ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBI1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBI2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBI3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 3) < 0) ∧
    (0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBI1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBI2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBI3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 4)) ∧
    (0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBI1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBI2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBI3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 6)) ∧
    (0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBI1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBI2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBI3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 7)) ∧
    ((ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDF1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDF2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDF3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 0) < 0) ∧
    ((ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDF1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDF2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDF3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 1) < 0) ∧
    ((ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDF1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDF2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDF3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 2) < 0) ∧
    (0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDF1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDF2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDF3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 4)) ∧
    (0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDF1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDF2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDF3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 6)) ∧
    (0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDF1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDF2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDF3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 7)) ∧
    (0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDF1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDF2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDF3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 8)) ∧
    (0 < vBG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) ∧
    ((ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 0) < 0) ∧
    ((ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 2) < 0) ∧
    ((ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 3) < 0) ∧
    ((ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 4) < 0) ∧
    (0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 7)) ∧
    (0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 8)) ∧
    (0 < vDG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) ∧
    ((ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 0) < 0) ∧
    ((ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 1) < 0) ∧
    ((ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 2) < 0) ∧
    ((ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 4) < 0) ∧
    (0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 7)) ∧
    (0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 8)) := by
  refine ⟨-1033/200, 143/200, 74/125, -1883/500, -13/100, 122/125, 453/125, 1/5, ?_, ?_, ?_⟩
  · unfold NFShape; norm_num
  · norm_num
  · simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vBE1, vBE2, vBE3, vBI1, vBI2, vBI3, vDF1, vDF2, vDF3, vBG1, vBG2, vBG3, vDG1, vDG2, vDG3]
    norm_num

end QuadView

end Minimality.H29
