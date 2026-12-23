module

public import Minimality.Type29.QuadViews
public import Minimality.Type29.ArcView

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

/-! ### Part 2: the five views (row orientation: `v3 > 0` or `v3 = 0`, 012, 015, 023, 035 down at `Y`).
`vBE`: line 015/124, `vBI`: 015/356, `vDF`: 035/1456, `vBG`: 015/234, `vDG`: 035/234.  The arc ends are `P = -vBE`, `Q = -vBG`. -/

def vBG3 (h c k : ℝ) : ℝ := (h*(c - k + 1))
def vDG1 (a c e k : ℝ) : ℝ := (-a*(c + e - k + 1))
def vDG2 (a b h e : ℝ) : ℝ := (-e*(a - b - h + 1))
def vDG3 (a b h c e k : ℝ) : ℝ := (a*e + b*c - b*k + b + c*h - c - h*k + h + k - 1)
noncomputable def YDG (N : NF29 x) (a b h c e k : ℝ) : ℝ³ := Y N (vDG1 a c e k) (vDG2 a b h e) (vDG3 a b h c e k)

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

/-- **Rows at the view DG** (rim 1435).  Edge-on facets (3, 6) are handled by the tilt `w = (x 1 - x 3)`; the others are given as explicit
polynomials. -/
theorem rows_DG (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (h3 : 0 < vDG3 a b h c e k)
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

/-! ### Part 3: rows and modes as linear forms in `UU, BB, CC, UB, UC, BC` (row_frame) -/

/-! ### Satisfiability on a real shape (rounded second line of `t29G4/F.txt`) -/

end QuadView

end Minimality.H29
