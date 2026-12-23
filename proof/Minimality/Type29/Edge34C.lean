module

public import Minimality.Type29.CertTree

/-!
# Type 29: the edge 34 with the rim 1435, for `D4 > 0`

`v = F3 x F6` (the common direction of the facets 035 and 234) gives the row `⟪v, x3 - x4⟫ ≤ 0` of the rim 1435; `v' = F3 x F7` (035 and 346) gives the row `0 ≤ ⟪-v', x1 - x4⟫`.

* Case B: `w = (k - h) v - v_z (x2 - x0)` is horizontal (`F5 · w = 0`), as in Type29/Edge34.lean (Hydrogen).
* Case A: `w = h v - v_z (x0 - x5)` is horizontal, with `F7 · w` of the wrong sign.  With `B = x4 - x6`, `C = x5 - x6`, the second row gives `0 ≤ (1 - t) ⟪B, B⟫ + t ⟪B, C⟫`, because `-v'` is a positive combination of
  `x3 - x6` and `B`, and `(s + t - 1) (x1 - x4) = (1 - t) B + t C`.  This bounds the one term of the wrong sign: `caseA_row14`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView

namespace Minimality.H29.Edge34

section geom
variable {x : Fin 7 → ℝ³}

/-- **Any row of the rims 0143, 1235, 1435** at any view `v` of the closed cone, with a direction `d` that enters the open cone from `v`. -/
theorem row_gen (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (m : Fin 3) {v d : Fin 3 → ℝ}
    (hv : ∀ i, 0 < -rimSgn m i * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∨
      (0 ≤ -rimSgn m i * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧ 0 < -rimSgn m i * ffp a b h c e k s t (d 0) (d 1) (d 2) i)) (j : Fin 4) :
    0 ≤ ⟪x (rimPair m j).1 - x (rimPair m j).2, Y N (v 0) (v 1) (v 2)⟫ := by
  obtain ⟨K, hK, hKi⟩ := exists_K _ _ hv
  have hW : ConeW (rimSgn m) a b h c e k s t ![-v 0, -v 1, -v 2] := by
    intro i
    show 0 ≤ rimSgn m i * ffp a b h c e k s t (-v 0) (-v 1) (-v 2) i
    have e : ffp a b h c e k s t (-v 0) (-v 1) (-v 2) i = -ffp a b h c e k s t (v 0) (v 1) (v 2) i := by
      fin_cases i <;> simp [ffp] <;> ring
    rw [e, mul_neg, ← neg_mul]
    rcases hv i with h | h
    exacts [h.le, h.1]
  have hI : ConeS (rimSgn m) a b h c e k s t ![-(K * v 0 + d 0), -(K * v 1 + d 1), -(K * v 2 + d 2)] := by
    intro i
    show 0 < rimSgn m i * ffp a b h c e k s t (-(K * v 0 + d 0)) (-(K * v 1 + d 1)) (-(K * v 2 + d 2)) i
    have e : ffp a b h c e k s t (-(K * v 0 + d 0)) (-(K * v 1 + d 1)) (-(K * v 2 + d 2)) i =
        -(K * ffp a b h c e k s t (v 0) (v 1) (v 2) i + ffp a b h c e k s t (d 0) (d 1) (d 2) i) := by
      fin_cases i <;> simp [ffp] <;> ring
    rw [e]
    have := hKi i
    linarith
  have r := weak_rows N hN ha2 hb0 L m hI hW j
  have e1 : Y N (-v 0) (-v 1) (-v 2) = -Y N (v 0) (v 1) (v 2) := by unfold Y; module
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, e1, inner_neg_right] at r
  rw [inner_sub_left]; linarith

/-- `(s + t - 1) Y` in the frame `x3 - x6, x4 - x6, x5 - x6`. -/
theorem frame_Y (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (w0 w1 w2 : ℝ) :
    (s + t - 1) • Y N w0 w1 w2 = -(((s + t - 1) * w2) • (x 3 - x 6) +
      (ffp a b h c e k s t w0 w1 w2 8) • (x 4 - x 6) + (ffp a b h c e k s t w0 w1 w2 7) • (x 5 - x 6)) := by
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel,
    show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, h6]
  simp [ffp, Y]; module

/-- **The row of 1 against 4 at a view in the plane of the facet 346** bounds `⟪x4 - x6, x5 - x6⟫` from below. -/
theorem bound_BC (N : NF29 x) (hOB : OB6 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1)
    {u0 u1 u2 : ℝ} (h5 : u2 ≤ 0) (h7 : ffp a b h c e k s t u0 u1 u2 7 = 0) (h8 : ffp a b h c e k s t u0 u1 u2 8 < 0)
    (r : 0 ≤ ⟪x 1 - x 4, Y N u0 u1 u2⟫) : 0 ≤ (1 - t) * ⟪x 4 - x 6, x 4 - x 6⟫ + t * ⟪x 4 - x 6, x 5 - x 6⟫ := by
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hY := frame_Y N L u0 u1 u2
  rw [h7, zero_smul, add_zero] at hY
  have h14 : (s + t - 1) • (x 1 - x 4) = (1 - t) • (x 4 - x 6) + t • (x 5 - x 6) := by
    have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
    rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, h6]
    module
  have e1 : (s + t - 1) * ((s + t - 1) * ⟪x 1 - x 4, Y N u0 u1 u2⟫) =
      -((s + t - 1) * u2) * ((1 - t) * ⟪x 3 - x 6, x 4 - x 6⟫ + t * ⟪x 3 - x 6, x 5 - x 6⟫) +
      -(ffp a b h c e k s t u0 u1 u2 8) * ((1 - t) * ⟪x 4 - x 6, x 4 - x 6⟫ + t * ⟪x 4 - x 6, x 5 - x 6⟫) := by
    rw [← real_inner_smul_right, ← real_inner_smul_left, hY, h14]
    simp only [inner_neg_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (x 3 - x 6) (x 4 - x 6), real_inner_comm (x 3 - x 6) (x 5 - x 6), real_inner_comm (x 4 - x 6) (x 5 - x 6)]
    ring
  have p0 := mul_nonneg hsg.le (mul_nonneg hsg.le r)
  have p1 : (1 - t) * ⟪x 3 - x 6, x 4 - x 6⟫ + t * ⟪x 3 - x 6, x 5 - x 6⟫ ≤ 0 :=
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) hUB) (mul_nonpos_of_nonneg_of_nonpos H.ht.le hUC)
  have p2 : 0 ≤ -((s + t - 1) * u2) := by linarith [mul_nonneg hsg.le (neg_nonneg.2 h5)]
  have p3 := mul_nonneg p2 (neg_nonneg.2 p1)
  by_contra hcon
  push Not at hcon
  have p4 := mul_pos (neg_pos.2 h8) (neg_pos.2 hcon)
  linarith

/-- `F3 x F6` and `F3 x F7`. -/
def v36 (a b h c e k : ℝ) : Fin 3 → ℝ := ![a * (e + (1 + c - k)), e * (a + 1 - b - h), (1 - b - h) * (1 + c - k) - a * e]
def v37 (a b h s t : ℝ) : Fin 3 → ℝ := ![a * (t + (s - 1)), t * (a + 1 - b - h), (1 - b - h) * (s - 1) - a * t]

/-- The signs of the facets on the cone of the rim 1435, oriented so that `⟪v, x3 - x4⟫ ≤ 0`. -/
def sg1435 : Fin 9 → ℝ := ![1, 1, 1, 1, 1, -1, 1, -1, -1]

/-- **The region of the rim 1435**, in the shape letters: the two views are in the cone, and the scalar conditions of the two cases. -/
structure Region34C (a b h c e k s t : ℝ) : Prop where
  hL : h < a
  hM : b * k + h * e < a * e + b * c
  hs : 1 < s
  ht : t < 1
  hk : h ≤ k
  hv : ∀ i, i ≠ 3 → i ≠ 6 → 0 < sg1435 i * ffp a b h c e k s t (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2) i
  hv' : ∀ i, i ≠ 3 → i ≠ 7 → 0 < sg1435 i * ffp a b h c e k s t (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2) i
  hA7 : ffp a b h c e k s t (-(v36 a b h c e k 2) * -a + h * v36 a b h c e k 0) (-(v36 a b h c e k 2) * (b - 1) + h * v36 a b h c e k 1) 0 7 ≤ 0
  hA8 : ffp a b h c e k s t (-(v36 a b h c e k 2) * -a + h * v36 a b h c e k 0) (-(v36 a b h c e k 2) * (b - 1) + h * v36 a b h c e k 1) 0 8 < 0
  hA : (1 - t) * -(ffp a b h c e k s t (-(v36 a b h c e k 2) * -a + h * v36 a b h c e k 0) (-(v36 a b h c e k 2) * (b - 1) + h * v36 a b h c e k 1) 0 7) <
    t * -(ffp a b h c e k s t (-(v36 a b h c e k 2) * -a + h * v36 a b h c e k 0) (-(v36 a b h c e k 2) * (b - 1) + h * v36 a b h c e k 1) 0 8)
  hB7 : ffp a b h c e k s t (-(v36 a b h c e k 2) * (a - c) + (k - h) * v36 a b h c e k 0) (-(v36 a b h c e k 2) * (-e - b) + (k - h) * v36 a b h c e k 1) 0 7 ≤ 0
  hB8 : ffp a b h c e k s t (-(v36 a b h c e k 2) * (a - c) + (k - h) * v36 a b h c e k 0) (-(v36 a b h c e k 2) * (-e - b) + (k - h) * v36 a b h c e k 1) 0 8 < 0

theorem sg_eq (i : Fin 9) : -rimSgn 2 i = sg1435 i := by fin_cases i <;> simp [rimSgn, sg1435]

/-- The region is not empty (an open shape of the sample, rounded). -/
example : Region34C (117) (1/4) (1/2) (409/4) (1/4) (1) (391/4) (1/4) := by
  constructor
  case hv => intro i h3 h6; fin_cases i <;> first | exact absurd rfl h3 | exact absurd rfl h6 | norm_num [sg1435, ffp, v36, Fin.ext_iff]
  case hv' => intro i h3 h6; fin_cases i <;> first | exact absurd rfl h3 | exact absurd rfl h6 | norm_num [sg1435, ffp, v37, Fin.ext_iff]
  all_goals norm_num [ffp, v36]

end geom

end Minimality.H29.Edge34
