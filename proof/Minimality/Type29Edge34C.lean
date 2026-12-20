module

public import Minimality.Type29CertTree

/-!
# Type 29: the edge 34 with the rim 1435, for `D4 > 0`

`v = F3 x F6` (the common direction of the facets 035 and 234) gives the row `⟪v, x3 - x4⟫ ≤ 0` of the rim 1435; `v' = F3 x F7` (035 and 346) gives the row `0 ≤ ⟪-v', x1 - x4⟫`.

* Case B: `w = (k - h) v - v_z (x2 - x0)` is horizontal (`F5 · w = 0`), as in Type29Edge34.lean (Hydrogen).
* Case A: `w = h v - v_z (x0 - x5)` is horizontal, with `F7 · w` of the wrong sign.  With `B = x4 - x6`, `C = x5 - x6`, the second row gives `0 ≤ (1 - t) ⟪B, B⟫ + t ⟪B, C⟫`, because `-v'` is a positive combination of
  `x3 - x6` and `B`, and `(s + t - 1) (x1 - x4) = (1 - t) B + t C`.  This bounds the one term of the wrong sign: `caseA_row14`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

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

/-- **Separation in case A with the wrong sign of `F7`**: `F5 · w = 0`, `F8 · w < 0`, `F7 · w ≤ 0`, when `(1 - t) |F7 · w| < t |F8 · w|`. -/
theorem caseA_row14 (N : NF29 x) (hOB : OB6 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hBC : 0 ≤ (1 - t) * ⟪x 4 - x 6, x 4 - x 6⟫ + t * ⟪x 4 - x 6, x 5 - x 6⟫) {w0 w1 : ℝ}
    (h8 : ffp a b h c e k s t w0 w1 0 8 < 0) (h7 : ffp a b h c e k s t w0 w1 0 7 ≤ 0)
    (hA : (1 - t) * -(ffp a b h c e k s t w0 w1 0 7) < t * -(ffp a b h c e k s t w0 w1 0 8)) : ⟪x 3 - x 4, Y N w0 w1 0⟫ < 0 := by
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  obtain ⟨hUB, hUC, _⟩ := hOB
  have hY := frame_Y N L w0 w1 0
  rw [mul_zero, zero_smul, zero_add] at hY
  have e1 : (s + t - 1) * ⟪x 3 - x 4, Y N w0 w1 0⟫ =
      -(ffp a b h c e k s t w0 w1 0 8 * (⟪x 3 - x 6, x 4 - x 6⟫ - ⟪x 4 - x 6, x 4 - x 6⟫) +
        ffp a b h c e k s t w0 w1 0 7 * (⟪x 3 - x 6, x 5 - x 6⟫ - ⟪x 4 - x 6, x 5 - x 6⟫)) := by
    rw [← real_inner_smul_right, hY, show x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) by abel]
    simp only [inner_neg_right, inner_sub_left, inner_add_right, real_inner_smul_right]
    ring
  have p1 := mul_nonneg H.ht.le (mul_nonneg_of_nonpos_of_nonpos h8.le hUB)
  have p2 := mul_nonneg H.ht.le (mul_nonneg_of_nonpos_of_nonpos h7 hUC)
  have p3 := mul_nonneg (neg_nonneg.2 h7) hBC
  have p4 := mul_pos (sub_pos.2 hA) hB
  by_contra hcon
  push Not at hcon
  have p5 := mul_nonneg H.ht.le (mul_nonneg hsg.le hcon)
  rw [e1] at p5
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

theorem row_36 (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : Region34C a b h c e k s t) :
    0 ≤ ⟪x 3 - x 4, Y N (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2)⟫ := by
  refine row_gen N hN ha2 hb0 L 2 (v := v36 a b h c e k) (d := ![0, 0, -1]) (fun i => ?_) 2
  rw [sg_eq]
  by_cases h3 : i = 3
  · subst h3; right; constructor
    · refine le_of_eq ?_; simp [sg1435, ffp, v36]; ring
    · simpa [sg1435, ffp] using H.ha
  by_cases h6 : i = 6
  · subst h6; right; constructor
    · refine le_of_eq ?_; simp [sg1435, ffp, v36]; ring
    · simpa [sg1435, ffp] using H.he
  exact Or.inl (R.hv i h3 h6)

theorem row_37 (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : Region34C a b h c e k s t) :
    0 ≤ ⟪x 1 - x 4, Y N (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2)⟫ := by
  have hs1 : 0 < s - 1 := sub_pos.2 R.hs
  have hd : (s - 1) * (2 * t / (s - 1)) = 2 * t := by field_simp
  have hy : 0 < 2 * t / (s - 1) := div_pos (by linarith [H.ht]) hs1
  refine row_gen N hN ha2 hb0 L 2 (v := v37 a b h s t) (d := ![0, -(2 * t / (s - 1)), -1]) (fun i => ?_) 0
  rw [sg_eq]
  by_cases h3 : i = 3
  · subst h3; right; constructor
    · refine le_of_eq ?_; simp [sg1435, ffp, v37]; ring
    · have := mul_pos H.ha hy
      simp [sg1435, ffp]; linarith [H.ha]
  by_cases h7 : i = 7
  · subst h7; right; constructor
    · refine le_of_eq ?_; simp [sg1435, ffp, v37]; ring
    · simp [sg1435, ffp]; linarith [H.ht]
  exact Or.inl (R.hv' i h3 h7)

/-- The region is not empty (an open shape of the sample, rounded). -/
example : Region34C (117) (1/4) (1/2) (409/4) (1/4) (1) (391/4) (1/4) := by
  constructor
  case hv => intro i h3 h6; fin_cases i <;> first | exact absurd rfl h3 | exact absurd rfl h6 | norm_num [sg1435, ffp, v36, Fin.ext_iff]
  case hv' => intro i h3 h6; fin_cases i <;> first | exact absurd rfl h3 | exact absurd rfl h6 | norm_num [sg1435, ffp, v37, Fin.ext_iff]
  all_goals norm_num [ffp, v36]

def Region34CN (N : NF29 x) : Prop := Region34C (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem region34C_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (R : Region34CN N) : False := by
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have H := cvx_of N ha2 hb0
  have hc := cases34 N hN hOB R.hL (by nlinarith [R.hM])
  unfold Region34CN at R
  generalize -N.a0 = a, N.b0 = b, N.h0 = h, -N.a2 = c, -N.b2 = e, N.h2 = k, N.s = s, N.t = t at L H R
  have r := row_36 N hN ha2 hb0 L H R
  have r' := row_37 N hN ha2 hb0 L H R
  have hz : 0 < -(v36 a b h c e k 2) := by simpa [sg1435, ffp] using R.hv 5 (by decide) (by decide)
  have hz' : 0 < -(v37 a b h s t 2) := by simpa [sg1435, ffp] using R.hv' 5 (by decide) (by decide)
  have h8' : ffp a b h c e k s t (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2) 8 < 0 := by
    have := R.hv' 8 (by decide) (by decide)
    simp only [sg1435, Matrix.cons_val] at this; linarith
  have h7' : ffp a b h c e k s t (v37 a b h s t 0) (v37 a b h s t 1) (v37 a b h s t 2) 7 = 0 := by simp [ffp, v37]; ring
  have key : ∀ β p0 p1 p2 : ℝ, 0 ≤ β → -(v36 a b h c e k 2) * p2 + β * v36 a b h c e k 2 = 0 → 0 ≤ ⟪x 3 - x 4, Y N p0 p1 p2⟫ →
      0 ≤ ⟪x 3 - x 4, Y N (-(v36 a b h c e k 2) * p0 + β * v36 a b h c e k 0) (-(v36 a b h c e k 2) * p1 + β * v36 a b h c e k 1) 0⟫ := by
    intro β p0 p1 p2 hβ h0 hp
    have e1 : Y N (-(v36 a b h c e k 2) * p0 + β * v36 a b h c e k 0) (-(v36 a b h c e k 2) * p1 + β * v36 a b h c e k 1) 0 =
        (-(v36 a b h c e k 2)) • Y N p0 p1 p2 + β • Y N (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2) := by
      rw [← h0]; unfold Y; module
    rw [e1, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonneg (mul_nonneg hz.le hp) (mul_nonneg hβ r)
  rcases hc with ⟨hC, h05⟩ | ⟨hC, h20⟩
  · have d1 := diff_Y N L 0 5
    simp [rimCpt] at d1
    rw [← neg_sub (x 0) (x 5)] at d1
    have k1 := key h (-a) (b - 1) h H.hh.le (by ring) (by rw [d1, inner_neg_right, real_inner_comm]; linarith)
    exact absurd k1 (not_le.2 (caseA_row14 N hOB L H (bound_BC N hOB L H R.ht (by linarith) h7' h8' r') R.hA8 R.hA7 R.hA))
  · have d1 := diff_Y N L 2 0
    simp [rimCpt] at d1
    rw [← neg_sub (x 2) (x 0)] at d1
    have k1 := key (k - h) (a - c) (-e - b) (k - h) (sub_nonneg.2 R.hk) (by ring)
      (by rw [show a - c = -c + a by ring, d1, inner_neg_right, real_inner_comm]; linarith)
    exact absurd k1 (not_le.2 (sep N hOB L H le_rfl R.hB8.le (Or.inr R.hB8) (mul_nonneg_of_nonpos_of_nonpos R.hB7 hC)))

end geom

/-- The open statement `CertTree.StageGOpen29Q`, outside `Region34CN`. -/
def StageGOpen29Q2 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → False

theorem stageGOpen29Q_of_Q2 (hQ : StageGOpen29Q2) : CertTree.StageGOpen29Q := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B
  have hD := hS.1.1.stageGDomain
  by_cases h34C : Region34CN N
  · exact region34C_false N hI hD.ha2 hD.hb0 hD.hOB h34C
  · exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C

end Minimality.H29.Edge34
