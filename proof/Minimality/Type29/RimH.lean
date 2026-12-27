module

public import Minimality.Type29.Edge34

/-!
# Type 29: the rim 01465 along the edge 12

At the view `x2 - x1`, `z4 < z6` (`e < t k` and one row of the rim 0143 or 1435) and `z6 < z5` (one row of the rim 1235).
Let `p i = ⟪x i - x 1, x 2 - x 1⟫`.  Given these two, the rim can only fail with `p4 ≤ 0`, `p0 ≤ 0` and `p0 ≤ p5` together (`modesE2`), and then `x2 - x1` has no positive square (`joint`):
`h |x2 - x1|² = Z p4 - H p5 + k p0`, `Z = k a - h c`, `H = k b + h e`.
No condition on `a e + b c` against `H`, and none on `h c` against `a (k - 1)`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29K1
open Minimality.H29 Minimality.H29.QuadView Minimality.H29.StageG
open Minimality.H29.RimCerts

namespace Minimality.H29.RimH
open Minimality.H29.Edge34 Minimality.LexCell Minimality.GenQuad

/-- The rim 01465, and the facets on its two sides. -/
def cycE : ZMod 5 → Fin 7 := ![0, 1, 4, 6, 5]
def upE : Finset (Fin 9) := {1, 5}
def dnE : Finset (Fin 9) := {0, 2, 3, 4, 6, 7, 8}

/-- The joint failure contradicts `0 < |x2 - x1|²`. -/
private theorem joint {a b c e h k s t p0 p3 p4 p5 : ℝ} (hh : 0 < h) (hk0 : 0 < k) (hZ : 0 < k * a - h * c) (hH : 0 < k * b + h * e) (ht : 0 < t)
    (hm : s < 1 → (1 - s) * (k * b + h * e - k) ≤ t * (k * a - h * c)) (q4 : p4 ≤ 0) (q0 : p0 ≤ 0) (q05 : p0 ≤ p5) (q46 : p4 < s * p4 + t * p5)
    (e0 : p0 = -a * p4 + b * p5 + h * p3) (vv : 0 < -c * p4 + -e * p5 + k * p3) : False := by
  subst e0
  have w := mul_pos hh vv
  rcases le_total 0 p5 with h5 | h5
  · linarith [mul_nonneg hZ.le (neg_nonneg.2 q4), mul_nonneg hH.le h5, mul_nonneg hk0.le (neg_nonneg.2 q0)]
  · have w5 := mul_nonneg ht.le (neg_nonneg.2 h5)
    rcases le_or_gt 1 s with hs | hs
    · linarith [mul_nonneg (sub_nonneg.2 hs) (neg_nonneg.2 q4)]
    · have hs0 := sub_pos.2 hs
      have w' := mul_pos hs0 w
      have w1 := mul_pos hZ (sub_pos.2 q46)
      have w2 := mul_nonneg (mul_pos hk0 hs0).le (sub_nonneg.2 q05)
      have w3 := mul_nonneg (neg_nonneg.2 h5) (sub_nonneg.2 (hm hs))
      linarith

section geom
variable {x : Fin 7 → ℝ³}

/-- The common direction of the facets 035 and 346. -/
def v37 (a b h s t : ℝ) : Fin 3 → ℝ := ![a * (t + (s - 1)), t * (a + 1 - b - h), (1 - b - h) * (s - 1) - a * t]

/-- **The failure modes of 01465 as a joint statement**: if `y6 < y4` and `y5 < y6`, then the failure needs `y1 ≤ y4`, `y1 ≤ y0` and `y5 ≤ y0` together. -/
theorem modesE2 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {v d : Fin 3 → ℝ}
    (hv : ∀ i, 0 < (if i ∈ upE then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∨
      (0 ≤ (if i ∈ upE then (1 : ℝ) else -1) * ffp a b h c e k s t (v 0) (v 1) (v 2) i ∧
        0 < (if i ∈ upE then (1 : ℝ) else -1) * ffp a b h c e k s t (d 0) (d 1) (d 2) i)) :
    let y := fun i => ⟪x i, Y N (v 0) (v 1) (v 2)⟫
    y 4 ≤ y 6 ∨ y 6 ≤ y 5 ∨ (y 1 ≤ y 4 ∧ y 1 ≤ y 0 ∧ y 5 ≤ y 0) := by
  intro y
  have hm := Exchange.rim5 N hN L (r := cycE) (by decide) (U := upE) (D := dnE) (by decide) (by decide) hv
  replace hm : ¬ Exchange.Cls (fun i => y (cycE i)) := hm
  have b : cycE 0 = 0 ∧ cycE 1 = 1 ∧ cycE 2 = 4 ∧ cycE 3 = 6 ∧ cycE 4 = 5 := by decide
  simp only [Exchange.Cls, Exchange.Cl, b] at hm
  clear_value y
  clear b hv
  grind

/-- **Region W9**: the cone of 01465 at the edge 12 (`hbe`, `hga`, `hF3`), the line of 035 and 346 in the cone of 0143 or 1435 (`hbt`, `g0`, `g2`), `e < t k`, and two conditions that only matter for `b + h ≤ 1` and for `s < 1`. -/
structure RegionW9 (a b h c e k s t : ℝ) : Prop where
  hbe : 0 < s * k - (1 - t) * c - s * e
  hga : 0 < t * (k - c) - (1 - s) * e
  hF3 : a * e - (1 - b - h) * c - a * k < 0
  hte : e < t * k
  hbt : 0 < t * a - (s - 1) * (1 - b - h)
  g0 : 0 < (k * b + h * e) * (a * (s + t - 1)) + (k * a - h * c) * (t * (a + (1 - b - h))) - (a * e + b * c) * (t * a - (s - 1) * (1 - b - h))
  g2 : 0 < (b * (1 - k) + e * (1 - h)) * (a * (s + t - 1)) + (a * (1 - k) - c * (1 - h)) * (t * (a + (1 - b - h))) +
    (a * e + b * c) * (t * a - (s - 1) * (1 - b - h))
  hp : b + h ≤ 1 → 0 ≤ b * (1 - k) + e * (1 - h)
  hm : s < 1 → (1 - s) * (k * b + h * e - k) ≤ t * (k * a - h * c)

theorem w9_false (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hg : k ≤ 1 + c)
    (R : RegionW9 a b h c e k s t) : False := by
  obtain ⟨hbe, hga, hF3, hte, hbt, g0, g2, hp, hmm⟩ := R
  have ha := H.ha
  have he := H.he
  have hh := H.hh
  have hs := H.hs
  have ht := H.ht
  have hk0 := H.hk
  have ht0 : 0 < 1 - t := sub_pos.2 ht1
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hM : 0 < a * e + b * c := add_pos (mul_pos ha he) (mul_pos H.hb H.hc)
  have hZ := H.x0F4
  have hH : 0 < k * b + h * e := add_pos (mul_pos hk0 H.hb) (mul_pos hh he)
  have hal := H.x0F8
  have han : 0 < a + (1 - b - h) := by
    have hscaled : 0 < (a + (1 - b - h)) * s := by
      nlinarith only [hal, mul_pos hsg ha]
    exact pos_of_mul_pos_left hscaled hs.le
  -- the row 1, 4
  have r1 : 0 ≤ ⟪x 1 - x 4, Y N (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2)⟫ := by
    have q4 := mul_pos han (sub_pos.2 hte)
    have q4' := mul_pos hal he
    have q6 := mul_pos han H.x2F7
    have q8 := mul_pos hsg hal
    rcases lt_or_ge (h * (s + t - 1)) (t * a - (s - 1) * (1 - b - h)) with g1 | g1
    · have q1 := mul_pos ha (sub_pos.2 g1)
      refine row_gen N hN ha2 hb0 L 0 (v := v37 a b h s t) (d := ![0, 0, 1]) ?_ 1
      facing_lex only [rimSgn, v37] [q1, q4, q4', q6, q8, ha, hh, hbt, hsg, g0, g2, mul_pos ha hbt, hal, hM, ht]
    · have q1 := mul_nonneg ha.le (sub_nonneg.2 g1)
      have q1' := mul_pos hh ha
      have q3 := mul_pos ha hbt
      have q7 := mul_pos hs hbt
      refine row_gen N hN ha2 hb0 L 2 (v := v37 a b h s t) (d := ![a, (1 - b - h) - (t * a - (s - 1) * (1 - b - h)), 0]) ?_ 0
      facing_lex only [rimSgn, v37] [q1, q1', q3, q4, q4', q6, q7, q8, hbt, hsg, g0, g2, ha, hh, hal, hM]
  -- the frame
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by simpa [rimCpt] using coord N L 2
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have v14 : (s + t - 1) • (x 1 - x 4) = (1 - t) • (x 4 - x 6) + t • (x 5 - x 6) := by
    rw [h46, h56, show x 1 - x 4 = -(x 4 - x 1) by abel]; module
  have v21 : (s + t - 1) • (x 2 - x 1) = ((s + t - 1) * k) • (x 3 - x 6) + (-(s * k - (1 - t) * c - s * e)) • (x 4 - x 6) +
      (-(t * (k - c) - (1 - s) * e)) • (x 5 - x 6) := by
    rw [h36, h46, h56, h2]; module
  have hY1 : (s + t - 1) • Y N (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2) =
      ((s + t - 1) * (t * a - (s - 1) * (1 - b - h))) • (x 3 - x 6) + ((s + t - 1) * ((1 - t) * a - s * b - s * h + s)) • (x 4 - x 6) := by
    have hY := frame_Y N L (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2)
    have f8 : ffp a b h c e k s t (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2) 8 = -((s + t - 1) * ((1 - t) * a - s * b - s * h + s)) := by
      simp [ffp, v37]; ring
    have f7 : ffp a b h c e k s t (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2) 7 = 0 := by simp [ffp, v37]; ring
    have f5 : v37 a b h s t 2 = -(t * a - (s - 1) * (1 - b - h)) := by simp [v37]; ring
    rw [hY, f8, f7, f5]; module
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hs2 := mul_pos hsg hsg
  -- the rows in the frame
  have q1 : 0 ≤ (t * a - (s - 1) * (1 - b - h)) * ((1 - t) * ⟪x 3 - x 6, x 4 - x 6⟫ + t * ⟪x 3 - x 6, x 5 - x 6⟫) +
      ((1 - t) * a - s * b - s * h + s) * ((1 - t) * ⟪x 4 - x 6, x 4 - x 6⟫ + t * ⟪x 4 - x 6, x 5 - x 6⟫) := by
    refine nonneg_of_mul_nonneg_right ?_ hsg
    have p := mul_nonneg hs2.le r1
    have e1 : (s + t - 1) * (s + t - 1) * ⟪x 1 - x 4, Y N (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2)⟫ =
        ⟪(s + t - 1) • (x 1 - x 4), (s + t - 1) • Y N (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2)⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [e1, v14, hY1] at p
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at p
    rw [real_inner_comm (x 3 - x 6) (x 4 - x 6), real_inner_comm (x 3 - x 6) (x 5 - x 6), real_inner_comm (x 4 - x 6) (x 5 - x 6)] at p
    linarith
  have gv : ∀ z : ℝ³, (s + t - 1) * ⟪z, x 2 - x 1⟫ = (s + t - 1) * k * ⟪z, x 3 - x 6⟫ - (s * k - (1 - t) * c - s * e) * ⟪z, x 4 - x 6⟫ -
      (t * (k - c) - (1 - s) * e) * ⟪z, x 5 - x 6⟫ := by
    intro z
    rw [← real_inner_smul_right, v21, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    ring
  have hdu : (1 - t) * ⟪x 3 - x 6, x 4 - x 6⟫ + t * ⟪x 3 - x 6, x 5 - x 6⟫ ≤ 0 := by
    linarith [mul_nonneg ht0.le (neg_nonneg.2 hUB), mul_nonneg ht.le (neg_nonneg.2 hUC)]
  have hD : 0 ≤ (1 - t) * ⟪x 4 - x 6, x 4 - x 6⟫ + t * ⟪x 4 - x 6, x 5 - x 6⟫ := by
    refine nonneg_of_mul_nonneg_right ?_ hal
    linarith [mul_nonneg hbt.le (neg_nonneg.2 hdu)]
  -- `z4 < z6`
  have s46 : ⟪x 4 - x 6, x 2 - x 1⟫ < 0 := by
    have p := gv (x 4 - x 6)
    rw [real_inner_comm (x 3 - x 6) (x 4 - x 6)] at p
    have p1 := mul_nonneg (mul_nonneg (mul_nonneg ht.le hsg.le) hk0.le) (neg_nonneg.2 hUB)
    have p2 := mul_nonneg hga.le hD
    have p3 := mul_pos (mul_pos hsg (sub_pos.2 hte)) hBB
    have p4 : t * ((s + t - 1) * ⟪x 4 - x 6, x 2 - x 1⟫) < 0 := by rw [p]; linarith
    by_contra hcon
    push Not at hcon
    linarith [mul_nonneg ht.le (mul_nonneg hsg.le hcon)]
  -- `z6 < z5`
  have s65 : 0 < ⟪x 5 - x 6, x 2 - x 1⟫ := by
    rcases lt_or_ge (1 - b - h) 0 with hn | hn
    · have hn' : 0 < -(1 - b - h) := by linarith
      have r21 : 0 ≤ ⟪x 2 - x 1, Y N a (1 - b - h) 0⟫ := by
        have q0 := mul_pos hh hM
        have q0' := mul_nonneg (sub_nonneg.2 h1) hZ.le
        have q1 := mul_pos hh ha
        have q2 := mul_nonneg (sub_nonneg.2 h1) H.x5F2.le
        have q4 := mul_pos hk0 hn'
        have q6 := mul_nonneg hn'.le (by linarith : 0 ≤ 1 + c - k)
        have q6' := mul_pos ha he
        refine row_gen N hN ha2 hb0 L 1 (v := ![a, 1 - b - h, 0]) (d := ![0, 0, -1]) ?_ 0
        facing_lex only [rimSgn] [q0, q0', q1, q2, q4, q6, q6', hn', hal, hbt, ha, hM, hh]
      have hYA : (s + t - 1) • Y N a (1 - b - h) 0 = ((1 - t) * a - s * b - s * h + s) • (x 4 - x 6) + (t * a - (s - 1) * (1 - b - h)) • (x 5 - x 6) := by
        have hY := frame_Y N L a (1 - b - h) 0
        have f8 : ffp a b h c e k s t a (1 - b - h) 0 8 = -((1 - t) * a - s * b - s * h + s) := by simp [ffp]; ring
        have f7 : ffp a b h c e k s t a (1 - b - h) 0 7 = -(t * a - (s - 1) * (1 - b - h)) := by simp [ffp]; ring
        rw [f8, f7] at hY
        rw [hY]; module
      have q21 : 0 ≤ ((1 - t) * a - s * b - s * h + s) * ⟪x 4 - x 6, x 2 - x 1⟫ + (t * a - (s - 1) * (1 - b - h)) * ⟪x 5 - x 6, x 2 - x 1⟫ := by
        have p := mul_nonneg hsg.le r21
        rw [← real_inner_smul_right, hYA, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 4 - x 6) (x 2 - x 1),
          real_inner_comm (x 5 - x 6) (x 2 - x 1)] at p
        exact p
      by_contra hcon
      push Not at hcon
      linarith [mul_nonneg hbt.le (neg_nonneg.2 hcon), mul_pos hal (neg_pos.2 s46)]
    · have hp0 := hp (by linarith)
      have r21 : 0 ≤ ⟪x 2 - x 1, Y N 1 0 0⟫ := by
        refine row_gen N hN ha2 hb0 L 1 (v := ![1, 0, 0]) (d := ![0, 0, -1]) ?_ 0
        facing_lex only [rimSgn] [hH, hh, hp0, hn, he, ht, ht0, hM, ha]
      have p := mul_nonneg hsg.le r21
      rw [← real_inner_smul_right, show Y N 1 0 0 = x 1 - x 4 by unfold Y; module, v14, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (x 4 - x 6) (x 2 - x 1), real_inner_comm (x 5 - x 6) (x 2 - x 1)] at p
      by_contra hcon
      push Not at hcon
      linarith [mul_nonneg ht.le (neg_nonneg.2 hcon), mul_pos ht0 (neg_pos.2 s46)]
  -- the rim 01465
  have hm := modesE2 N hN L (v := ![-c, -e, k]) (d := ![0, 0, -1]) (by
    facing_lex only [upE] [hZ, hM, H.x24, H.x4F2, H.x5F2, H.x2F3, hF3, hbe, hga, ha, he, hk0, hs, ht])
  have hYv : Y N (-c) (-e) k = -(x 2 - x 1) := by rw [h2]; unfold Y; module
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hYv, inner_neg_right] at hm
  have i0 := congrArg (fun z => ⟪z, x 2 - x 1⟫) (show x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) by simpa [rimCpt] using coord N L 0)
  have i2 := congrArg (fun z => ⟪z, x 2 - x 1⟫) h2
  have i6 := congrArg (fun z => ⟪z, x 2 - x 1⟫) h6
  simp only [inner_add_left, real_inner_smul_left] at i0 i2 i6
  have hvv : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  rw [i2] at hvv
  have j0 := inner_sub_left (𝕜 := ℝ) (x 0) (x 1) (x 2 - x 1)
  have j4 := inner_sub_left (𝕜 := ℝ) (x 4) (x 1) (x 2 - x 1)
  have j5 := inner_sub_left (𝕜 := ℝ) (x 5) (x 1) (x 2 - x 1)
  have j6 := inner_sub_left (𝕜 := ℝ) (x 6) (x 1) (x 2 - x 1)
  rw [inner_sub_left] at s46 s65
  rcases hm with hm | hm | ⟨m1, m2, m3⟩
  · linarith
  · linarith
  · exact joint hh hk0 hZ hH ht hmm (by linarith) (by linarith) (by linarith) (by linarith) i0 hvv

/-- `RegionW9` in the letters of the normal form. -/
def RegionW9N (N : NF29 x) : Prop := RegionW9 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionW9_false (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (ht1 : N.t < 1) (h1 : N.h0 ≤ 1) (hg : N.a2 + N.h2 ≤ 1) (R : RegionW9N N) : False :=
  w9_false N hN hOB ha2 hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N ha2 hb0) ht1 h1 (by linarith) R

end geom

end Minimality.H29.RimH
