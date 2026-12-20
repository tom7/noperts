module

public import Minimality.Type29Arc6

/-!
# Type 29: more rim rows (seg14, BD, DE), the BG tilt, and the certificate lemma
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

/-! ### The three new views

`vSeg`: the edge `x1 x4` (facets 124, 1456 edge-on), `vBD`: the edge `x0 x5` (facets 015, 035 edge-on), `vDE`: line 035/124.
-/

def vSeg1 (a b h c e k s t : ℝ) : ℝ := (-1)
def vSeg2 (a b h c e k s t : ℝ) : ℝ := (0)
def vSeg3 (a b h c e k s t : ℝ) : ℝ := (0)
noncomputable def YSeg (N : NF29 x) (a b h c e k s t : ℝ) : ℝ³ := Y N (vSeg1 a b h c e k s t) (vSeg2 a b h c e k s t) (vSeg3 a b h c e k s t)

def vBD1 (a b h c e k s t : ℝ) : ℝ := (-a)
def vBD2 (a b h c e k s t : ℝ) : ℝ := (b - 1)
def vBD3 (a b h c e k s t : ℝ) : ℝ := (h)
noncomputable def YBD (N : NF29 x) (a b h c e k s t : ℝ) : ℝ³ := Y N (vBD1 a b h c e k s t) (vBD2 a b h c e k s t) (vBD3 a b h c e k s t)

def vDE1 (a b h c e k s t : ℝ) : ℝ := (a*(e - k))
def vDE2 (a b h c e k s t : ℝ) : ℝ := (-e*(b + h - 1))
def vDE3 (a b h c e k s t : ℝ) : ℝ := (k*(b + h - 1))
noncomputable def YDE (N : NF29 x) (a b h c e k s t : ℝ) : ℝ³ := Y N (vDE1 a b h c e k s t) (vDE2 a b h c e k s t) (vDE3 a b h c e k s t)

/-! ### Rows -/

/-- **Rows at the view along `x1 x4`** (rim 1235; for `b + h ≤ 1`, where facet 035 is down or edge-on).  Facets 124 and 1456 are edge-on and
turned up by the tilt `w = x1 - x0`; facets 015, 234 are decided by `h > 0`, `e > 0`; facet 035 by `b + h ≤ 1`. -/
theorem rows_seg14 (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (hbh : b + h ≤ 1)
    (f0 : dnF (ffp a b h c e k s t (vSeg1 a b h c e k s t) (vSeg2 a b h c e k s t) (vSeg3 a b h c e k s t) 0) (tl N (x 1 - x 0) 0))
    (f2 : dnF (ffp a b h c e k s t (vSeg1 a b h c e k s t) (vSeg2 a b h c e k s t) (vSeg3 a b h c e k s t) 2) (tl N (x 1 - x 0) 2))
    (f7 : upF (ffp a b h c e k s t (vSeg1 a b h c e k s t) (vSeg2 a b h c e k s t) (vSeg3 a b h c e k s t) 7) (tl N (x 1 - x 0) 7))
    (f8 : upF (ffp a b h c e k s t (vSeg1 a b h c e k s t) (vSeg2 a b h c e k s t) (vSeg3 a b h c e k s t) 8) (tl N (x 1 - x 0) 8)) :
    ⟪x 2, YSeg N a b h c e k s t⟫ ≤ ⟪x 1, YSeg N a b h c e k s t⟫ ∧ ⟪x 2, YSeg N a b h c e k s t⟫ ≤ ⟪x 3, YSeg N a b h c e k s t⟫ ∧ ⟪x 5, YSeg N a b h c e k s t⟫ ≤ ⟪x 1, YSeg N a b h c e k s t⟫ ∧ ⟪x 5, YSeg N a b h c e k s t⟫ ≤ ⟪x 3, YSeg N a b h c e k s t⟫ := by
  have hh : 0 < h := by rw [L.hh]; exact N.hh0
  have he : 0 < e := by rw [L.he]; linarith [N.hb2]
  have e4 : ff N (vSeg1 a b h c e k s t) (vSeg2 a b h c e k s t) (vSeg3 a b h c e k s t) 4 = 0 := by
    rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vSeg1, vSeg2, vSeg3] <;> ring
  have t4 : 0 < tl N (x 1 - x 0) 4 := facet_gt (by decide) (by decide)
  have e5 : ff N (vSeg1 a b h c e k s t) (vSeg2 a b h c e k s t) (vSeg3 a b h c e k s t) 5 = 0 := by
    rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vSeg1, vSeg2, vSeg3] <;> ring
  have t5 : 0 < tl N (x 1 - x 0) 5 := facet_gt (by decide) (by decide)
  have t3 : tl N (x 1 - x 0) 3 < 0 := facet_lt (by decide) (by decide)
  have f1 : Dn N (vSeg1 a b h c e k s t) (vSeg2 a b h c e k s t) (vSeg3 a b h c e k s t) (x 1 - x 0) 1 := Or.inl (by rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vSeg1, vSeg2, vSeg3]; linarith)
  have f3 : Dn N (vSeg1 a b h c e k s t) (vSeg2 a b h c e k s t) (vSeg3 a b h c e k s t) (x 1 - x 0) 3 := by
    rcases lt_or_eq_of_le hbh with hlt | heq
    · exact Or.inl (by rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vSeg1, vSeg2, vSeg3]; linarith)
    · exact Or.inr ⟨by rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vSeg1, vSeg2, vSeg3]; linarith, t3⟩
  have f6 : Up N (vSeg1 a b h c e k s t) (vSeg2 a b h c e k s t) (vSeg3 a b h c e k s t) (x 1 - x 0) 6 := Or.inl (by rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vSeg1, vSeg2, vSeg3]; linarith)
  have hne : ff N (vSeg1 a b h c e k s t) (vSeg2 a b h c e k s t) (vSeg3 a b h c e k s t) 1 ≠ 0 := by
    rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vSeg1, vSeg2, vSeg3]; intro hz; linarith
  have h3 : 0 ≤ vSeg3 a b h c e k s t := le_of_eq (by simp only [vSeg3])
  exact rows1235G N hN ha2 (v1 := vSeg1 a b h c e k s t) (v2 := vSeg2 a b h c e k s t) (v3 := vSeg3 a b h c e k s t) (x 1 - x 0) h3 hne (Up_edge e5 t5)
    (Dn_of_p L f0) f1 (Dn_of_p L f2) f3 (Up_edge e4 t4) f6 (Up_of_p L f7) (Up_of_p L f8)

/-- **Rows at the view BD** (rim 0143, the edge `x0 x5`).  Facets 015 and 035 are edge-on and turned up by the tilt `w = x5 - x2`. -/
theorem rows_BD (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (hb0 : 0 < b)
    (f0 : dnF (ffp a b h c e k s t (vBD1 a b h c e k s t) (vBD2 a b h c e k s t) (vBD3 a b h c e k s t) 0) (tl N (x 5 - x 2) 0))
    (f2 : dnF (ffp a b h c e k s t (vBD1 a b h c e k s t) (vBD2 a b h c e k s t) (vBD3 a b h c e k s t) 2) (tl N (x 5 - x 2) 2))
    (f4 : dnF (ffp a b h c e k s t (vBD1 a b h c e k s t) (vBD2 a b h c e k s t) (vBD3 a b h c e k s t) 4) (tl N (x 5 - x 2) 4))
    (f6 : dnF (ffp a b h c e k s t (vBD1 a b h c e k s t) (vBD2 a b h c e k s t) (vBD3 a b h c e k s t) 6) (tl N (x 5 - x 2) 6))
    (f7 : upF (ffp a b h c e k s t (vBD1 a b h c e k s t) (vBD2 a b h c e k s t) (vBD3 a b h c e k s t) 7) (tl N (x 5 - x 2) 7))
    (f8 : upF (ffp a b h c e k s t (vBD1 a b h c e k s t) (vBD2 a b h c e k s t) (vBD3 a b h c e k s t) 8) (tl N (x 5 - x 2) 8)) :
    ⟪x 1, YBD N a b h c e k s t⟫ ≤ ⟪x 0, YBD N a b h c e k s t⟫ ∧ ⟪x 1, YBD N a b h c e k s t⟫ ≤ ⟪x 4, YBD N a b h c e k s t⟫ ∧ ⟪x 3, YBD N a b h c e k s t⟫ ≤ ⟪x 0, YBD N a b h c e k s t⟫ ∧ ⟪x 3, YBD N a b h c e k s t⟫ ≤ ⟪x 4, YBD N a b h c e k s t⟫ := by
  have hb0' : 0 < N.b0 := by rw [← L.hb]; exact hb0
  have e1 : ff N (vBD1 a b h c e k s t) (vBD2 a b h c e k s t) (vBD3 a b h c e k s t) 1 = 0 := by
    rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vBD1, vBD2, vBD3] <;> ring
  have t1 : 0 < tl N (x 5 - x 2) 1 := facet_gt (by decide) (by decide)
  have e3 : ff N (vBD1 a b h c e k s t) (vBD2 a b h c e k s t) (vBD3 a b h c e k s t) 3 = 0 := by
    rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vBD1, vBD2, vBD3] <;> ring
  have t3 : 0 < tl N (x 5 - x 2) 3 := facet_gt (by decide) (by decide)
  have h3 : 0 < vBD3 a b h c e k s t := by simp only [vBD3]; rw [L.hh]; exact N.hh0
  exact rows0143 N hN hb0' (v1 := vBD1 a b h c e k s t) (v2 := vBD2 a b h c e k s t) (v3 := vBD3 a b h c e k s t) (x 5 - x 2) h3
    (Dn_of_p L f0) (Up_edge e1 t1) (Dn_of_p L f2) (Up_edge e3 t3) (Dn_of_p L f4) (Dn_of_p L f6) (Up_of_p L f7) (Up_of_p L f8)

/-- **Rows at the view DE** (rim 1235, line 035/124, for `b + h > 1`).  Facets 035 (down) and 124 (up) are edge-on and handled by the tilt `w = x1 - x0`. -/
theorem rows_DE (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (h3 : 0 < vDE3 a b h c e k s t)
    (f0 : dnF (ffp a b h c e k s t (vDE1 a b h c e k s t) (vDE2 a b h c e k s t) (vDE3 a b h c e k s t) 0) (tl N (x 1 - x 0) 0))
    (f1 : dnF (ffp a b h c e k s t (vDE1 a b h c e k s t) (vDE2 a b h c e k s t) (vDE3 a b h c e k s t) 1) (tl N (x 1 - x 0) 1))
    (f2 : dnF (ffp a b h c e k s t (vDE1 a b h c e k s t) (vDE2 a b h c e k s t) (vDE3 a b h c e k s t) 2) (tl N (x 1 - x 0) 2))
    (f6 : upF (ffp a b h c e k s t (vDE1 a b h c e k s t) (vDE2 a b h c e k s t) (vDE3 a b h c e k s t) 6) (tl N (x 1 - x 0) 6))
    (f7 : upF (ffp a b h c e k s t (vDE1 a b h c e k s t) (vDE2 a b h c e k s t) (vDE3 a b h c e k s t) 7) (tl N (x 1 - x 0) 7))
    (f8 : upF (ffp a b h c e k s t (vDE1 a b h c e k s t) (vDE2 a b h c e k s t) (vDE3 a b h c e k s t) 8) (tl N (x 1 - x 0) 8)) :
    ⟪x 2, YDE N a b h c e k s t⟫ ≤ ⟪x 1, YDE N a b h c e k s t⟫ ∧ ⟪x 2, YDE N a b h c e k s t⟫ ≤ ⟪x 3, YDE N a b h c e k s t⟫ ∧ ⟪x 5, YDE N a b h c e k s t⟫ ≤ ⟪x 1, YDE N a b h c e k s t⟫ ∧ ⟪x 5, YDE N a b h c e k s t⟫ ≤ ⟪x 3, YDE N a b h c e k s t⟫ := by
  have e3 : ff N (vDE1 a b h c e k s t) (vDE2 a b h c e k s t) (vDE3 a b h c e k s t) 3 = 0 := by
    rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vDE1, vDE2, vDE3] <;> ring
  have t3 : tl N (x 1 - x 0) 3 < 0 := facet_lt (by decide) (by decide)
  have e4 : ff N (vDE1 a b h c e k s t) (vDE2 a b h c e k s t) (vDE3 a b h c e k s t) 4 = 0 := by
    rw [ff_eq L]; simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vDE1, vDE2, vDE3] <;> ring
  have t4 : 0 < tl N (x 1 - x 0) 4 := facet_gt (by decide) (by decide)
  exact rows1235 N hN ha2 (v1 := vDE1 a b h c e k s t) (v2 := vDE2 a b h c e k s t) (v3 := vDE3 a b h c e k s t) (x 1 - x 0) h3
    (Dn_of_p L f0) (Dn_of_p L f1) (Dn_of_p L f2) (Dn_edge e3 t3) (Up_edge e4 t4) (Up_of_p L f6) (Up_of_p L f7) (Up_of_p L f8)

/-! ### Rows as linear forms (`form_V_ij`: `z_i ≤ z_j` at the view `V`) -/

/-- Row `z2 ≤ z1` at the view along `x1 x4`, as a linear form. -/
theorem form_seg14_21 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 2, YSeg N a b h c e k s t⟫ ≤ ⟪x 1, YSeg N a b h c e k s t⟫) :
    lfrm (-k*(s + t - 1)) (c*t - c - e*s + k*s) (-c*t + e*s - e + k*t)
      (0) (1 - t) (t) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (-k*(s + t - 1))) (β := (c*t - c - e*s + k*s)) (γ := (-c*t + e*s - e + k*t)) (u := (0)) (q := (1 - t)) (r := (t))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vSeg1, vSeg2, vSeg3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Row `z1 ≤ z0` at the view BD, as a linear form. -/
theorem form_BD_10 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 1, YBD N a b h c e k s t⟫ ≤ ⟪x 0, YBD N a b h c e k s t⟫) :
    lfrm (h*(s + t - 1)) (-a*t + a - b*s - h*s) (a*t + b*s - b - h*t)
      (h*(s + t - 1)) (-a*t + a - b*s - h*s + s) (a*t + b*s - b - h*t - s + 1) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (h*(s + t - 1))) (β := (-a*t + a - b*s - h*s)) (γ := (a*t + b*s - b - h*t)) (u := (h*(s + t - 1))) (q := (-a*t + a - b*s - h*s + s)) (r := (a*t + b*s - b - h*t - s + 1))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vBD1, vBD2, vBD3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Row `z1 ≤ z4` at the view BD, as a linear form. -/
theorem form_BD_14 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 1, YBD N a b h c e k s t⟫ ≤ ⟪x 4, YBD N a b h c e k s t⟫) :
    lfrm (0) (t - 1) (-t)
      (h*(s + t - 1)) (-a*t + a - b*s - h*s + s) (a*t + b*s - b - h*t - s + 1) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (0)) (β := (t - 1)) (γ := (-t)) (u := (h*(s + t - 1))) (q := (-a*t + a - b*s - h*s + s)) (r := (a*t + b*s - b - h*t - s + 1))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vBD1, vBD2, vBD3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Row `z3 ≤ z0` at the view BD, as a linear form. -/
theorem form_BD_30 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 3, YBD N a b h c e k s t⟫ ≤ ⟪x 0, YBD N a b h c e k s t⟫) :
    lfrm ((h - 1)*(s + t - 1)) (-a*t + a - b*s - h*s + s) (a*t + b*s - b - h*t + t)
      (h*(s + t - 1)) (-a*t + a - b*s - h*s + s) (a*t + b*s - b - h*t - s + 1) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := ((h - 1)*(s + t - 1))) (β := (-a*t + a - b*s - h*s + s)) (γ := (a*t + b*s - b - h*t + t)) (u := (h*(s + t - 1))) (q := (-a*t + a - b*s - h*s + s)) (r := (a*t + b*s - b - h*t - s + 1))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vBD1, vBD2, vBD3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Row `z3 ≤ z4` at the view BD, as a linear form. -/
theorem form_BD_34 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 3, YBD N a b h c e k s t⟫ ≤ ⟪x 4, YBD N a b h c e k s t⟫) :
    lfrm (-s - t + 1) (s + t - 1) (0)
      (h*(s + t - 1)) (-a*t + a - b*s - h*s + s) (a*t + b*s - b - h*t - s + 1) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (-s - t + 1)) (β := (s + t - 1)) (γ := (0)) (u := (h*(s + t - 1))) (q := (-a*t + a - b*s - h*s + s)) (r := (a*t + b*s - b - h*t - s + 1))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vBD1, vBD2, vBD3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-- Row `z5 ≤ z1` at the view DE, as a linear form. -/
theorem form_DE_51 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hz : ⟪x 5, YDE N a b h c e k s t⟫ ≤ ⟪x 1, YDE N a b h c e k s t⟫) :
    lfrm (0) (s) (1 - s)
      (k*(b + h - 1)*(s + t - 1)) ((e - k)*(a*t - a + b*s + h*s - s)) (-a*e*t + a*k*t - b*e*s + b*e - b*k*t - e*h*s + e*h + e*s - e - h*k*t + k*t) UU BB CC UB UC BC ≤ 0 := by
  have := row_frame N (m := N.s + N.t - 1) (by linarith [N.hst]) hz (α := (0)) (β := (s)) (γ := (1 - s)) (u := (k*(b + h - 1)*(s + t - 1))) (q := ((e - k)*(a*t - a + b*s + h*s - s))) (r := (-a*e*t + a*k*t - b*e*s + b*e - b*k*t - e*h*s + e*h + e*s - e - h*k*t + k*t))
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; nf29_vec N)
    (by obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L; unfold Y; simp only [vDE1, vDE2, vDE3]; nf29_vec N)
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := G
  unfold lfrm; linear_combination this

/-! ### The BG tilt exists (no parameter `w`) -/

/-- The explicit tilt at the view BG: `Y` at `(0, -(e+1)/(c-k+1), -1)`. -/
noncomputable def wBG (N : NF29 x) (a b h c e k s t : ℝ) : ℝ³ := Y N 0 (-((e + 1) / (c - k + 1))) (-1)

/-- **Tilt at BG.**  If `vBG3 = h (c - k + 1) > 0` (the normals of 015 and 234 are not parallel), `wBG` turns both edge-on facets
015 and 234 down: `⟨N015, w⟩ < 0` and `⟨N234, w⟩ < 0`. -/
theorem BG_tilt (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (h3 : 0 < vBG3 a b h c e k s t) :
    tl N (wBG N a b h c e k s t) 1 < 0 ∧ tl N (wBG N a b h c e k s t) 6 < 0 := by
  have hh : 0 < h := by rw [L.hh]; exact N.hh0
  have ha : 0 < a := by rw [L.ha]; linarith [N.ha0]
  have hck : 0 < c - k + 1 := by
    simp only [vBG3] at h3
    by_contra hn; push Not at hn; nlinarith [mul_nonneg hh.le (neg_nonneg.2 hn)]
  have hM : (e + 1) / (c - k + 1) * (c - k + 1) = e + 1 := div_mul_cancel₀ _ hck.ne'
  unfold tl wBG
  constructor
  · rw [inner_Y]
    refine mul_neg_of_pos_of_neg (stageG_D2pos N) ?_
    rw [ff_eq L, ffp_1]; linarith
  · rw [inner_Y]
    refine mul_neg_of_pos_of_neg (stageG_D2pos N) ?_
    rw [ff_eq L, ffp_6]
    have : 1 - -c - k = c - k + 1 := by ring
    rw [this]; nlinarith [hM]

/-- **Rows at the view BG, without a tilt parameter.**  As `rows_BG`, with the tie-breaking tilt the explicit `wBG`. -/
theorem rows_BG' (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (h3 : 0 < vBG3 a b h c e k s t)
    (f0 : dnF (ffp a b h c e k s t (vBG1 a b h c e k s t) (vBG2 a b h c e k s t) (vBG3 a b h c e k s t) 0) (tl N (wBG N a b h c e k s t) 0))
    (f2 : dnF (ffp a b h c e k s t (vBG1 a b h c e k s t) (vBG2 a b h c e k s t) (vBG3 a b h c e k s t) 2) (tl N (wBG N a b h c e k s t) 2))
    (f3 : dnF (ffp a b h c e k s t (vBG1 a b h c e k s t) (vBG2 a b h c e k s t) (vBG3 a b h c e k s t) 3) (tl N (wBG N a b h c e k s t) 3))
    (f4 : dnF (ffp a b h c e k s t (vBG1 a b h c e k s t) (vBG2 a b h c e k s t) (vBG3 a b h c e k s t) 4) (tl N (wBG N a b h c e k s t) 4))
    (f7 : upF (ffp a b h c e k s t (vBG1 a b h c e k s t) (vBG2 a b h c e k s t) (vBG3 a b h c e k s t) 7) (tl N (wBG N a b h c e k s t) 7))
    (f8 : upF (ffp a b h c e k s t (vBG1 a b h c e k s t) (vBG2 a b h c e k s t) (vBG3 a b h c e k s t) 8) (tl N (wBG N a b h c e k s t) 8)) :
    ⟪x 1, YBG N a b h c e k s t⟫ ≤ ⟪x 4, YBG N a b h c e k s t⟫ ∧ ⟪x 1, YBG N a b h c e k s t⟫ ≤ ⟪x 5, YBG N a b h c e k s t⟫ ∧
      ⟪x 3, YBG N a b h c e k s t⟫ ≤ ⟪x 4, YBG N a b h c e k s t⟫ ∧ ⟪x 3, YBG N a b h c e k s t⟫ ≤ ⟪x 5, YBG N a b h c e k s t⟫ := by
  obtain ⟨t1, t6⟩ := BG_tilt N L h3
  exact rows_BG N hN L (wBG N a b h c e k s t) t1 t6 h3 f0 f2 f3 f4 f7 f8

/-! ### The certificate lemma (pure algebra) -/

/-- A linear form in `UU, BB, CC, UB, UC, BC` with the given coefficients. -/
def lin6 (c : Fin 6 → ℝ) (UU BB CC UB UC BC : ℝ) : ℝ :=
  c 0 * UU + c 1 * BB + c 2 * CC + c 3 * UB + c 4 * UC + c 5 * BC

/-- The coefficients of `lfrm α β γ u q r`. -/
def lfc (α β γ u q r : ℝ) : Fin 6 → ℝ :=
  ![α * u, β * q, γ * r, α * q + β * u, α * r + γ * u, β * r + γ * q]

theorem lfrm_eq_lin6 (α β γ u q r UU BB CC UB UC BC : ℝ) :
    lfrm α β γ u q r UU BB CC UB UC BC = lin6 (lfc α β γ u q r) UU BB CC UB UC BC := by
  simp [lfrm, lin6, lfc]

/-- **Certificate, forms `≥ 0`.**  If finitely many linear forms are `≥ 0`, and a nonnegative combination has diagonal coefficients
`≤ 0`, one of them `< 0`, and off-diagonal coefficients `≥ 0`, then `UU, BB, CC > 0`, `UB, UC, BC ≤ 0` is contradictory. -/
theorem cert_general {ι : Type*} (s : Finset ι) (c : ι → Fin 6 → ℝ) (μ : ι → ℝ) {UU BB CC UB UC BC : ℝ}
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hF : ∀ i ∈ s, 0 ≤ lin6 (c i) UU BB CC UB UC BC)
    (hUU : 0 < UU) (hBB : 0 < BB) (hCC : 0 < CC) (hUB : UB ≤ 0) (hUC : UC ≤ 0) (hBC : BC ≤ 0)
    (d0 : ∑ i ∈ s, μ i * c i 0 ≤ 0) (d1 : ∑ i ∈ s, μ i * c i 1 ≤ 0) (d2 : ∑ i ∈ s, μ i * c i 2 ≤ 0)
    (hd : ∑ i ∈ s, μ i * c i 0 < 0 ∨ ∑ i ∈ s, μ i * c i 1 < 0 ∨ ∑ i ∈ s, μ i * c i 2 < 0)
    (o3 : 0 ≤ ∑ i ∈ s, μ i * c i 3) (o4 : 0 ≤ ∑ i ∈ s, μ i * c i 4) (o5 : 0 ≤ ∑ i ∈ s, μ i * c i 5) : False := by
  have key : ∑ i ∈ s, μ i * lin6 (c i) UU BB CC UB UC BC =
      (∑ i ∈ s, μ i * c i 0) * UU + (∑ i ∈ s, μ i * c i 1) * BB + (∑ i ∈ s, μ i * c i 2) * CC +
        (∑ i ∈ s, μ i * c i 3) * UB + (∑ i ∈ s, μ i * c i 4) * UC + (∑ i ∈ s, μ i * c i 5) * BC := by
    simp only [lin6, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  have h0 : 0 ≤ ∑ i ∈ s, μ i * lin6 (c i) UU BB CC UB UC BC :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hμ i hi) (hF i hi))
  rw [key] at h0
  have p0 := mul_nonpos_of_nonpos_of_nonneg d0 hUU.le
  have p1 := mul_nonpos_of_nonpos_of_nonneg d1 hBB.le
  have p2 := mul_nonpos_of_nonpos_of_nonneg d2 hCC.le
  have p3 := mul_nonpos_of_nonneg_of_nonpos o3 hUB
  have p4 := mul_nonpos_of_nonneg_of_nonpos o4 hUC
  have p5 := mul_nonpos_of_nonneg_of_nonpos o5 hBC
  rcases hd with h | h | h
  · linarith [mul_neg_of_neg_of_pos h hUU]
  · linarith [mul_neg_of_neg_of_pos h hBB]
  · linarith [mul_neg_of_neg_of_pos h hCC]

/-- **Certificate, forms `≤ 0`** (the convention of `lfrm`, `row_frame`): the same with all signs reversed. -/
theorem cert_general_le {ι : Type*} (s : Finset ι) (c : ι → Fin 6 → ℝ) (μ : ι → ℝ) {UU BB CC UB UC BC : ℝ}
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hF : ∀ i ∈ s, lin6 (c i) UU BB CC UB UC BC ≤ 0)
    (hUU : 0 < UU) (hBB : 0 < BB) (hCC : 0 < CC) (hUB : UB ≤ 0) (hUC : UC ≤ 0) (hBC : BC ≤ 0)
    (d0 : 0 ≤ ∑ i ∈ s, μ i * c i 0) (d1 : 0 ≤ ∑ i ∈ s, μ i * c i 1) (d2 : 0 ≤ ∑ i ∈ s, μ i * c i 2)
    (hd : 0 < ∑ i ∈ s, μ i * c i 0 ∨ 0 < ∑ i ∈ s, μ i * c i 1 ∨ 0 < ∑ i ∈ s, μ i * c i 2)
    (o3 : ∑ i ∈ s, μ i * c i 3 ≤ 0) (o4 : ∑ i ∈ s, μ i * c i 4 ≤ 0) (o5 : ∑ i ∈ s, μ i * c i 5 ≤ 0) : False := by
  have key : ∑ i ∈ s, μ i * lin6 (c i) UU BB CC UB UC BC =
      (∑ i ∈ s, μ i * c i 0) * UU + (∑ i ∈ s, μ i * c i 1) * BB + (∑ i ∈ s, μ i * c i 2) * CC +
        (∑ i ∈ s, μ i * c i 3) * UB + (∑ i ∈ s, μ i * c i 4) * UC + (∑ i ∈ s, μ i * c i 5) * BC := by
    simp only [lin6, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  have h0 : ∑ i ∈ s, μ i * lin6 (c i) UU BB CC UB UC BC ≤ 0 :=
    Finset.sum_nonpos (fun i hi => mul_nonpos_of_nonneg_of_nonpos (hμ i hi) (hF i hi))
  rw [key] at h0
  have p0 := mul_nonneg d0 hUU.le
  have p1 := mul_nonneg d1 hBB.le
  have p2 := mul_nonneg d2 hCC.le
  have p3 := mul_nonneg_of_nonpos_of_nonpos o3 hUB
  have p4 := mul_nonneg_of_nonpos_of_nonpos o4 hUC
  have p5 := mul_nonneg_of_nonpos_of_nonpos o5 hBC
  rcases hd with h | h | h
  · linarith [mul_pos h hUU]
  · linarith [mul_pos h hBB]
  · linarith [mul_pos h hCC]

/-! ### The instance: `z3 ≤ z1` at the arc end `Q` -/

/-- Coefficients of the mode `z3 ≤ z1` at `Q` (`mode_Q_31`). -/
def cQ31 (a b h c e k s t : ℝ) : Fin 6 → ℝ :=
  lfc (-s - t + 1) (s) (t) (-h*(c - k + 1)*(s + t - 1))
    (a*c*t - a*c - a*e*s - a*k*t + a*k + a*t - a + c*h*s + e*h*s - h*k*s + h*s) ((a - h)*(-c*t + e*s - e + k*t - t))
/-- Coefficients of the row `z3 ≤ z4` at DG (`form_DG_34`). -/
def cDG34 (a b h c e k s t : ℝ) : Fin 6 → ℝ :=
  lfc (-s - t + 1) (s + t - 1) (0) ((s + t - 1)*(a*e + b*c - b*k + b + c*h - c - h*k + h + k - 1))
    (-(c + e - k + 1)*(a*t - a + b*s + h*s - s)) (-(a - b - h + 1)*(-c*t + e*s - e + k*t - t))
/-- Coefficients of the row `z3 ≤ z5` at DG (`form_DG_35`). -/
def cDG35 (a b h c e k s t : ℝ) : Fin 6 → ℝ :=
  lfc (-s - t + 1) (0) (s + t - 1) ((s + t - 1)*(a*e + b*c - b*k + b + c*h - c - h*k + h + k - 1))
    (-(c + e - k + 1)*(a*t - a + b*s + h*s - s)) (-(a - b - h + 1)*(-c*t + e*s - e + k*t - t))

/-- The multipliers of three forms: the cofactors cancelling the `CC` and `BC` coefficients (up to the common sign). -/
def mu3a (_c1 c2 c3 : Fin 6 → ℝ) : ℝ := c2 5 * c3 2 - c2 2 * c3 5
def mu3b (c1 _c2 c3 : Fin 6 → ℝ) : ℝ := c3 5 * c1 2 - c3 2 * c1 5
def mu3c (c1 c2 _c3 : Fin 6 → ℝ) : ℝ := c1 5 * c2 2 - c1 2 * c2 5
/-- The `j`-th coefficient of the combination `mu3a * c1 + mu3b * c2 + mu3c * c3`. -/
def cmb3 (c1 c2 c3 : Fin 6 → ℝ) (j : Fin 6) : ℝ := mu3a c1 c2 c3 * c1 j + mu3b c1 c2 c3 * c2 j + mu3c c1 c2 c3 * c3 j

theorem cmb3_cancel (c1 c2 c3 : Fin 6 → ℝ) : cmb3 c1 c2 c3 2 = 0 ∧ cmb3 c1 c2 c3 5 = 0 := by
  simp only [cmb3, mu3a, mu3b, mu3c]; constructor <;> ring

/-- **`z3 ≤ z1` at `Q` is impossible**, given the rows `z3 ≤ z4`, `z3 ≤ z5` at DG, the Gram signs `UU > 0`, `BB ≥ 0`, `UB, UC ≤ 0`
and the signs of the three multipliers and of the `UU, BB, UB, UC` coefficients of the combination (all as hypotheses; the `CC`, `BC`
coefficients cancel identically). -/
theorem no_z31_Q (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {UU BB CC UB UC BC : ℝ} (G : GramEq N UU BB CC UB UC BC)
    (hUU : 0 < UU) (hBB : 0 ≤ BB) (hUB : UB ≤ 0) (hUC : UC ≤ 0)
    (m1 : 0 ≤ mu3a (cQ31 a b h c e k s t) (cDG34 a b h c e k s t) (cDG35 a b h c e k s t))
    (m2 : 0 ≤ mu3b (cQ31 a b h c e k s t) (cDG34 a b h c e k s t) (cDG35 a b h c e k s t))
    (m3 : 0 ≤ mu3c (cQ31 a b h c e k s t) (cDG34 a b h c e k s t) (cDG35 a b h c e k s t))
    (d0 : 0 < cmb3 (cQ31 a b h c e k s t) (cDG34 a b h c e k s t) (cDG35 a b h c e k s t) 0)
    (d1 : 0 ≤ cmb3 (cQ31 a b h c e k s t) (cDG34 a b h c e k s t) (cDG35 a b h c e k s t) 1)
    (d3 : cmb3 (cQ31 a b h c e k s t) (cDG34 a b h c e k s t) (cDG35 a b h c e k s t) 3 ≤ 0)
    (d4 : cmb3 (cQ31 a b h c e k s t) (cDG34 a b h c e k s t) (cDG35 a b h c e k s t) 4 ≤ 0)
    (hz31 : ⟪x 3, YQend N a b h c e k s t⟫ ≤ ⟪x 1, YQend N a b h c e k s t⟫)
    (hz34 : ⟪x 3, YDG N a b h c e k s t⟫ ≤ ⟪x 4, YDG N a b h c e k s t⟫)
    (hz35 : ⟪x 3, YDG N a b h c e k s t⟫ ≤ ⟪x 5, YDG N a b h c e k s t⟫) : False := by
  have f1 := mode_Q_31 N L G hz31
  have f2 := form_DG_34 N L G hz34
  have f3 := form_DG_35 N L G hz35
  rw [lfrm_eq_lin6] at f1 f2 f3
  obtain ⟨k2, k5⟩ := cmb3_cancel (cQ31 a b h c e k s t) (cDG34 a b h c e k s t) (cDG35 a b h c e k s t)
  have hl1 : lin6 (cQ31 a b h c e k s t) UU BB CC UB UC BC ≤ 0 := f1
  have hl2 : lin6 (cDG34 a b h c e k s t) UU BB CC UB UC BC ≤ 0 := f2
  have hl3 : lin6 (cDG35 a b h c e k s t) UU BB CC UB UC BC ≤ 0 := f3
  clear f1 f2 f3
  generalize cQ31 a b h c e k s t = c1 at *
  generalize cDG34 a b h c e k s t = c2 at *
  generalize cDG35 a b h c e k s t = c3 at *
  have key : mu3a c1 c2 c3 * lin6 c1 UU BB CC UB UC BC + mu3b c1 c2 c3 * lin6 c2 UU BB CC UB UC BC +
      mu3c c1 c2 c3 * lin6 c3 UU BB CC UB UC BC =
      cmb3 c1 c2 c3 0 * UU + cmb3 c1 c2 c3 1 * BB + cmb3 c1 c2 c3 2 * CC + cmb3 c1 c2 c3 3 * UB +
        cmb3 c1 c2 c3 4 * UC + cmb3 c1 c2 c3 5 * BC := by
    simp only [lin6, cmb3]; ring
  rw [k2, k5] at key
  have q1 := mul_nonpos_of_nonneg_of_nonpos m1 hl1
  have q2 := mul_nonpos_of_nonneg_of_nonpos m2 hl2
  have q3 := mul_nonpos_of_nonneg_of_nonpos m3 hl3
  have p0 := mul_pos d0 hUU
  have p1 := mul_nonneg d1 hBB
  have p3 := mul_nonneg_of_nonpos_of_nonpos d3 hUB
  have p4 := mul_nonneg_of_nonpos_of_nonpos d4 hUC
  linarith

/-! ### Satisfiability of the hypotheses on one exact shape each -/

/-- `rows_seg14` hypotheses, on a shape with `b + h < 1` (first line of `t29G4/F.txt`, rounded). -/
theorem sat_seg14 : ∃ a0 b0 h0 a2 b2 h2 s t : ℝ, NFShape h0 h2 a0 b2 a2 b0 s t ∧
    a2 < 0 ∧
    b0 + h0 ≤ 1 ∧
    (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vSeg1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vSeg2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vSeg3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 0) < 0 ∧
    (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vSeg1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vSeg2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vSeg3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 2) < 0 ∧
    0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vSeg1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vSeg2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vSeg3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 7) ∧
    0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vSeg1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vSeg2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vSeg3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 8) := by
  refine ⟨-4917/1000, 473/1000, 423/1000, -2079/500, -383/1000, 231/250, 4309/1000, 451/1000, ?_⟩
  unfold NFShape
  simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vSeg1, vSeg2, vSeg3, vBD1, vBD2, vBD3, vDE1, vDE2, vDE3, vBG1, vBG2, vBG3]
  norm_num

/-- `rows_BD` hypotheses (second line of `F.txt`, rounded; `b + h > 1`). -/
theorem sat_BD : ∃ a0 b0 h0 a2 b2 h2 s t : ℝ, NFShape h0 h2 a0 b2 a2 b0 s t ∧
    0 < b0 ∧
    (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBD1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBD2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBD3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 0) < 0 ∧
    (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBD1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBD2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBD3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 2) < 0 ∧
    (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBD1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBD2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBD3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 4) < 0 ∧
    (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBD1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBD2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBD3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 6) < 0 ∧
    0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBD1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBD2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBD3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 7) ∧
    0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBD1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBD2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBD3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 8) := by
  refine ⟨-1033/200, 143/200, 74/125, -1883/500, -13/100, 122/125, 453/125, 1/5, ?_⟩
  unfold NFShape
  simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vSeg1, vSeg2, vSeg3, vBD1, vBD2, vBD3, vDE1, vDE2, vDE3, vBG1, vBG2, vBG3]
  norm_num

/-- `rows_DE` hypotheses (same shape as `sat_BD`). -/
theorem sat_DE : ∃ a0 b0 h0 a2 b2 h2 s t : ℝ, NFShape h0 h2 a0 b2 a2 b0 s t ∧
    a2 < 0 ∧
    0 < vDE3 (-a0) b0 h0 (-a2) (-b2) h2 s t ∧
    (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDE1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDE2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDE3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 0) < 0 ∧
    (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDE1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDE2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDE3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 1) < 0 ∧
    (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDE1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDE2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDE3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 2) < 0 ∧
    0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDE1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDE2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDE3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 6) ∧
    0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDE1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDE2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDE3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 7) ∧
    0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vDE1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDE2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vDE3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 8) := by
  refine ⟨-1033/200, 143/200, 74/125, -1883/500, -13/100, 122/125, 453/125, 1/5, ?_⟩
  unfold NFShape
  simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vSeg1, vSeg2, vSeg3, vBD1, vBD2, vBD3, vDE1, vDE2, vDE3, vBG1, vBG2, vBG3]
  norm_num

/-- `rows_BG'` hypotheses (same shape). -/
theorem sat_BG_tilt : ∃ a0 b0 h0 a2 b2 h2 s t : ℝ, NFShape h0 h2 a0 b2 a2 b0 s t ∧
    0 < vBG3 (-a0) b0 h0 (-a2) (-b2) h2 s t ∧
    (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 0) < 0 ∧
    (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 2) < 0 ∧
    (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 3) < 0 ∧
    (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 4) < 0 ∧
    0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 7) ∧
    0 < (ffp (-a0) b0 h0 (-a2) (-b2) h2 s t (vBG1 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG2 (-a0) b0 h0 (-a2) (-b2) h2 s t) (vBG3 (-a0) b0 h0 (-a2) (-b2) h2 s t) 8) := by
  refine ⟨-1033/200, 143/200, 74/125, -1883/500, -13/100, 122/125, 453/125, 1/5, ?_⟩
  unfold NFShape
  simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, vSeg1, vSeg2, vSeg3, vBD1, vBD2, vBD3, vDE1, vDE2, vDE3, vBG1, vBG2, vBG3]
  norm_num

/-- The sign hypotheses of `no_z31_Q` on one exact shape (`b + h < 1`, as `sat_seg14`).  (The Gram and `z`-hypotheses are the
ones to be refuted, so they are not part of this check.) -/
theorem sat_no_z31_Q : ∃ a0 b0 h0 a2 b2 h2 s t : ℝ, NFShape h0 h2 a0 b2 a2 b0 s t ∧
    0 ≤ mu3a (cQ31 (-a0) b0 h0 (-a2) (-b2) h2 s t) (cDG34 (-a0) b0 h0 (-a2) (-b2) h2 s t) (cDG35 (-a0) b0 h0 (-a2) (-b2) h2 s t) ∧ 0 ≤ mu3b (cQ31 (-a0) b0 h0 (-a2) (-b2) h2 s t) (cDG34 (-a0) b0 h0 (-a2) (-b2) h2 s t) (cDG35 (-a0) b0 h0 (-a2) (-b2) h2 s t) ∧
    0 ≤ mu3c (cQ31 (-a0) b0 h0 (-a2) (-b2) h2 s t) (cDG34 (-a0) b0 h0 (-a2) (-b2) h2 s t) (cDG35 (-a0) b0 h0 (-a2) (-b2) h2 s t) ∧
    0 < cmb3 (cQ31 (-a0) b0 h0 (-a2) (-b2) h2 s t) (cDG34 (-a0) b0 h0 (-a2) (-b2) h2 s t) (cDG35 (-a0) b0 h0 (-a2) (-b2) h2 s t) 0 ∧ 0 ≤ cmb3 (cQ31 (-a0) b0 h0 (-a2) (-b2) h2 s t) (cDG34 (-a0) b0 h0 (-a2) (-b2) h2 s t) (cDG35 (-a0) b0 h0 (-a2) (-b2) h2 s t) 1 ∧
    cmb3 (cQ31 (-a0) b0 h0 (-a2) (-b2) h2 s t) (cDG34 (-a0) b0 h0 (-a2) (-b2) h2 s t) (cDG35 (-a0) b0 h0 (-a2) (-b2) h2 s t) 3 ≤ 0 ∧ cmb3 (cQ31 (-a0) b0 h0 (-a2) (-b2) h2 s t) (cDG34 (-a0) b0 h0 (-a2) (-b2) h2 s t) (cDG35 (-a0) b0 h0 (-a2) (-b2) h2 s t) 4 ≤ 0 := by
  refine ⟨-4917/1000, 473/1000, 423/1000, -2079/500, -383/1000, 231/250, 4309/1000, 451/1000, ?_⟩
  unfold NFShape
  norm_num [mu3a, mu3b, mu3c, cmb3, cQ31, cDG34, cDG35, lfc]

end QuadView

end Minimality.H29