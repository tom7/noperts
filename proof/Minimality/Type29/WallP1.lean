module

public import Minimality.Type29.WallQ72
public import Minimality.Type29.WallTheta
public import Minimality.Type29.WallTau

/-!
# Type 29, piece P1: the tie `q = 0` (`a (1 - k) = c (1 - h)`)

Letters `a = -a0, b = b0, h = h0, c = -a2, e = -b2, k = h2`; frame `U = x3 - x6`, `B = x4 - x6`, `C = x5 - x6`, `S = s + t - 1`.

* `row7B`: the rim `3 5 0 6` (rim 7 of `rimSgn12`) at the view `x6 - x4` (the direction `-B`), for `1 < s`.
  Its row `(3, 0)` reads `S (1 - h) ⟪U, B⟫ ≤ x0F8 ⟪B, B⟫ + x0F7 ⟪B, C⟫`.
* `caseA_core`: in the exchange case A, a view `w` with `0 ≤ ⟪x3 - x4, Y w⟫`, `F5 w ≥ 0`, `F8 w < 0`, `F7 w ≤ 0` and two scalar
  conditions is impossible (`OB6` + the rim-7 row).
* `caseA_q0`: the view `w = lam uA + v36` (rim 1435 at `v36` plus the case-A row `⟪x0 - x5, P⟫ ≤ 0`).
-/

@[expose] public section

noncomputable section

open Finset
open scoped RealInnerProductSpace
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.RimCerts12 Minimality.H29.Rim0235

namespace Minimality.H29.WallP1

variable {x : Fin 7 → ℝ³}

/-- **Rim 7 at the view `x6 - x4`** (`v = (-(s-1), -t, 0)`): the row `(3, 0)`. -/
theorem row7B (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hs1 : 1 < s) (ht1 : t < 1)
    (h2 : 0 < (s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))
    (h3 : 0 < t * a - (s - 1) * (1 - b - h)) :
    0 ≤ ⟪x 3 - x 0, Y N (-(s - 1)) (-t) 0⟫ := by
  have hs0 : 0 < s - 1 := sub_pos.2 hs1
  have hH : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have i0 := mul_pos hs0 hH
  have i0' := mul_pos H.ht H.x0F4
  have i1 := mul_pos hs0 H.hh
  have i4 := mul_pos H.ht H.hk
  have i6 := H.x2F7
  have i8 := mul_pos H.ht H.hs
  have i8' : 0 ≤ (s - 1) * (1 - t) := mul_nonneg hs0.le (by linarith)
  have r := row_gen12 N hN ha2 hb0 L 7 (v := ![-(s - 1), -t, 0]) (d := ![2, 0, -1]) (fun i => ?_) 0
  · simpa [rimPair12] using r
  fin_cases i
  · left; simp [rimSgn12, ffp]; nlinarith
  · left; simp [rimSgn12, ffp]; nlinarith
  · left; simp [rimSgn12, ffp]; nlinarith
  · left; simp [rimSgn12, ffp]; nlinarith
  · left; simp [rimSgn12, ffp]; nlinarith
  · right; constructor
    · simp [rimSgn12, ffp]
    · simp [rimSgn12, ffp]
  · left; simp [rimSgn12, ffp]; nlinarith
  · right; constructor
    · simp [rimSgn12, ffp]; nlinarith
    · simp [rimSgn12, ffp]; nlinarith [H.ht]
  · left; simp [rimSgn12, ffp]; nlinarith

/-- The view of `row7B` is `x6 - x4`. -/
theorem Y7B (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) :
    Y N (-(s - 1)) (-t) 0 = x 6 - x 4 := by
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  unfold Y
  rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, h6]
  module

/-- `S (x3 - x0)` in the frame. -/
theorem frame30 (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) :
    (s + t - 1) • (x 3 - x 0) = ((s + t - 1) * (1 - h)) • (x 3 - x 6) -
      ((1 - t) * a + s * (1 - b - h)) • (x 4 - x 6) - (t * a + (s - 1) * b - t * h + t) • (x 5 - x 6) := by
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h0 : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by
    rw [L.ha, neg_neg, L.hb, L.hh]; nf29_vec N
  rw [show x 3 - x 0 = (x 3 - x 1) - (x 0 - x 1) by abel, show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel,
    show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, h6, h0]
  module

/-- **Case A, the Gram step.**  A view `w` with `0 ≤ ⟪x3 - x4, Y w⟫` and the stated signs contradicts `OB6` and the rim-7 row. -/
theorem caseA_core (N : NF29 x) (hOB : OB6 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hR7 : 0 ≤ ⟪x 3 - x 0, Y N (-(s - 1)) (-t) 0⟫) {w0 w1 w2 : ℝ}
    (hT : 0 ≤ ⟪x 3 - x 4, Y N w0 w1 w2⟫) (h5 : 0 ≤ w2)
    (h8 : ffp a b h c e k s t w0 w1 w2 8 < 0) (h7 : ffp a b h c e k s t w0 w1 w2 7 ≤ 0)
    (hC4 : -(ffp a b h c e k s t w0 w1 w2 7) * ((1 - t) * a + s * (1 - b - h)) <
      -(ffp a b h c e k s t w0 w1 w2 8) * (t * a + (s - 1) * b - t * h + t))
    (hC5 : -(ffp a b h c e k s t w0 w1 w2 7) * ((s + t - 1) * (1 - h)) ≤
      (t * a + (s - 1) * b - t * h + t) * ((s + t - 1) * w2 + -(ffp a b h c e k s t w0 w1 w2 8))) : False := by
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hU : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hY := frame_Y N L w0 w1 w2
  have e1 : (s + t - 1) * ⟪x 3 - x 4, Y N w0 w1 w2⟫ =
      -((s + t - 1) * w2 * (⟪x 3 - x 6, x 3 - x 6⟫ - ⟪x 3 - x 6, x 4 - x 6⟫) +
        ffp a b h c e k s t w0 w1 w2 8 * (⟪x 3 - x 6, x 4 - x 6⟫ - ⟪x 4 - x 6, x 4 - x 6⟫) +
        ffp a b h c e k s t w0 w1 w2 7 * (⟪x 3 - x 6, x 5 - x 6⟫ - ⟪x 4 - x 6, x 5 - x 6⟫)) := by
    rw [← real_inner_smul_right, hY, show x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) by abel]
    generalize x 3 - x 6 = U; generalize x 4 - x 6 = B; generalize x 5 - x 6 = C
    simp only [inner_neg_right, inner_sub_left, inner_add_right, real_inner_smul_right, real_inner_comm U B]
    ring
  have e2 : (s + t - 1) * ⟪x 3 - x 0, Y N (-(s - 1)) (-t) 0⟫ =
      -((s + t - 1) * (1 - h) * ⟪x 3 - x 6, x 4 - x 6⟫ - ((1 - t) * a + s * (1 - b - h)) * ⟪x 4 - x 6, x 4 - x 6⟫ -
        (t * a + (s - 1) * b - t * h + t) * ⟪x 4 - x 6, x 5 - x 6⟫) := by
    rw [Y7B N L, ← real_inner_smul_left, frame30 N L, show x 6 - x 4 = -(x 4 - x 6) by abel]
    generalize x 3 - x 6 = U; generalize x 4 - x 6 = B; generalize x 5 - x 6 = C
    simp only [inner_neg_right, inner_sub_left, real_inner_smul_left, real_inner_comm B C]
  have hF7 := H.x0F7
  generalize ffp a b h c e k s t w0 w1 w2 8 = f8 at h8 hC4 hC5 e1
  generalize ffp a b h c e k s t w0 w1 w2 7 = f7 at h7 hC4 hC5 e1
  generalize ⟪x 3 - x 4, Y N w0 w1 w2⟫ = T at hT e1
  generalize ⟪x 3 - x 0, Y N (-(s - 1)) (-t) 0⟫ = R at hR7 e2
  generalize ⟪x 3 - x 6, x 3 - x 6⟫ = UU at hU e1
  generalize ⟪x 4 - x 6, x 4 - x 6⟫ = BB at hB e1 e2
  generalize ⟪x 3 - x 6, x 4 - x 6⟫ = UB at hUB e1 e2
  generalize ⟪x 3 - x 6, x 5 - x 6⟫ = UC at hUC e1
  generalize ⟪x 4 - x 6, x 5 - x 6⟫ = BC at hBC e1 e2
  have q1 : 0 ≤ (t * a + (s - 1) * b - t * h + t) * ((s + t - 1) * T) := mul_nonneg hF7.le (mul_nonneg hsg.le hT)
  have q2 : 0 ≤ (-f7) * ((s + t - 1) * R) := mul_nonneg (neg_nonneg.2 h7) (mul_nonneg hsg.le hR7)
  have p1 : 0 ≤ ((t * a + (s - 1) * b - t * h + t) * (s + t - 1) * w2) * UU :=
    mul_nonneg (mul_nonneg (mul_nonneg hF7.le hsg.le) h5) hU.le
  have p2 : ((t * a + (s - 1) * b - t * h + t) * ((s + t - 1) * w2 + -f8) - -f7 * ((s + t - 1) * (1 - h))) * UB ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hUB
  have p3 : 0 < (-f8 * (t * a + (s - 1) * b - t * h + t) - -f7 * ((1 - t) * a + s * (1 - b - h))) * BB :=
    mul_pos (by linarith) hB
  have p4 : ((t * a + (s - 1) * b - t * h + t) * -f7) * UC ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hF7.le (neg_nonneg.2 h7)) hUC
  rw [e1] at q1
  rw [e2] at q2
  linarith

/-- `Edge34.row_36` from the facings alone: rim 1435 at `v36` (facets 3 and 6 edge-on), the row `(3, 4)`. -/
theorem row36' (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hv : ∀ i, i ≠ 3 → i ≠ 6 → 0 < sg1435 i * ffp a b h c e k s t (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2) i) :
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
  exact Or.inl (hv i h3 h6)

/-- `F1 x F7`, oriented into the closed cone of the rim 0143 (`F5 ≤ 0`). -/
def v17 (a h s t : ℝ) : Fin 3 → ℝ := ![a * (s - 1), t * (a - h), -(h * (s - 1))]

/-- Rim 0143 at `v17` (facets 1 and 7 edge-on): the row `(3, 4)`. -/
theorem row17 (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (hs1 : 1 < s) (hL : h < a)
    (hv : ∀ i, i ≠ 1 → i ≠ 7 → 0 < -rimSgn 0 i * ffp a b h c e k s t (v17 a h s t 0) (v17 a h s t 1) (v17 a h s t 2) i) :
    0 ≤ ⟪x 3 - x 4, Y N (v17 a h s t 0) (v17 a h s t 1) (v17 a h s t 2)⟫ := by
  refine row_gen N hN ha2 hb0 L 0 (v := v17 a h s t) (d := ![1, -1, -1]) (fun i => ?_) 3
  by_cases h1 : i = 1
  · subst h1; right; constructor
    · refine le_of_eq ?_; simp [rimSgn, ffp, v17]; ring
    · simp [rimSgn, ffp]; linarith
  by_cases h7 : i = 7
  · subst h7; right; constructor
    · refine le_of_eq ?_; simp [rimSgn, ffp, v17]; ring
    · simp [rimSgn, ffp]; linarith
  exact Or.inl (hv i h1 h7)

/-- The case-A view `lam uA + v36`, `uA = (-a, b - 1, h)` (the row `⟪x0 - x5, P⟫ ≤ 0`). -/
def wA (a b h c e k lam : ℝ) : Fin 3 → ℝ :=
  ![lam * -a + v36 a b h c e k 0, lam * (b - 1) + v36 a b h c e k 1, lam * h + v36 a b h c e k 2]

/-- **The case-A certificate** at a shape: the rim-7 view, the `v36` view, and the scalar conditions of `caseA_core` at `wA`. -/
structure RegionP1A (a b h c e k s t lam : ℝ) : Prop where
  h2 : 0 < (s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))
  h3 : 0 < t * a - (s - 1) * (1 - b - h)
  hv : ∀ i, i ≠ 3 → i ≠ 6 → 0 < sg1435 i * ffp a b h c e k s t (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2) i
  hlam : 0 ≤ lam
  h5 : 0 ≤ wA a b h c e k lam 2
  h8 : ffp a b h c e k s t (wA a b h c e k lam 0) (wA a b h c e k lam 1) (wA a b h c e k lam 2) 8 < 0
  h7 : ffp a b h c e k s t (wA a b h c e k lam 0) (wA a b h c e k lam 1) (wA a b h c e k lam 2) 7 ≤ 0
  hC4 : -(ffp a b h c e k s t (wA a b h c e k lam 0) (wA a b h c e k lam 1) (wA a b h c e k lam 2) 7) *
      ((1 - t) * a + s * (1 - b - h)) <
    -(ffp a b h c e k s t (wA a b h c e k lam 0) (wA a b h c e k lam 1) (wA a b h c e k lam 2) 8) *
      (t * a + (s - 1) * b - t * h + t)
  hC5 : -(ffp a b h c e k s t (wA a b h c e k lam 0) (wA a b h c e k lam 1) (wA a b h c e k lam 2) 7) *
      ((s + t - 1) * (1 - h)) ≤
    (t * a + (s - 1) * b - t * h + t) * ((s + t - 1) * wA a b h c e k lam 2 +
      -(ffp a b h c e k s t (wA a b h c e k lam 0) (wA a b h c e k lam 1) (wA a b h c e k lam 2) 8))

/-- **Case A is impossible** on `RegionP1A`. -/
theorem caseA_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hs1 : 1 < s) (ht1 : t < 1) {lam : ℝ}
    (R : RegionP1A a b h c e k s t lam) (h05 : ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0) : False := by
  have r := row36' N hN ha2 hb0 L H R.hv
  have d1 := diff_Y N L 0 5
  simp [rimCpt] at d1
  rw [← neg_sub (x 0) (x 5)] at d1
  have hA : 0 ≤ ⟪x 3 - x 4, Y N (-a) (b - 1) h⟫ := by rw [d1, inner_neg_right, real_inner_comm]; linarith
  have w0 : wA a b h c e k lam 0 = lam * -a + v36 a b h c e k 0 := rfl
  have w1 : wA a b h c e k lam 1 = lam * (b - 1) + v36 a b h c e k 1 := rfl
  have w2 : wA a b h c e k lam 2 = lam * h + v36 a b h c e k 2 := rfl
  have hT : 0 ≤ ⟪x 3 - x 4, Y N (wA a b h c e k lam 0) (wA a b h c e k lam 1) (wA a b h c e k lam 2)⟫ := by
    have e1 : Y N (wA a b h c e k lam 0) (wA a b h c e k lam 1) (wA a b h c e k lam 2) =
        lam • Y N (-a) (b - 1) h + Y N (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2) := by
      rw [w0, w1, w2]; unfold Y; module
    rw [e1, inner_add_right, real_inner_smul_right]
    exact add_nonneg (mul_nonneg R.hlam hA) r
  exact caseA_core N hOB L H (row7B N hN ha2 hb0 L H hs1 ht1 R.h2 R.h3) hT R.h5 R.h8 R.h7 R.hC4 R.hC5

/-- The case-B view `lam uB + v36 + mu v17`, `uB = (a - c, -e - b, k - h)` (the row `⟪x2 - x0, P⟫ ≤ 0`). -/
def wB (a b h c e k s t lam mu : ℝ) : Fin 3 → ℝ :=
  ![lam * (a - c) + v36 a b h c e k 0 + mu * v17 a h s t 0, lam * (-e - b) + v36 a b h c e k 1 + mu * v17 a h s t 1,
    lam * (k - h) + v36 a b h c e k 2 + mu * v17 a h s t 2]

/-- **The case-B certificate** (separation `sep` at the edge 34). -/
structure RegionP1B (a b h c e k s t lam mu : ℝ) : Prop where
  hv : ∀ i, i ≠ 3 → i ≠ 6 → 0 < sg1435 i * ffp a b h c e k s t (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2) i
  hv17 : mu = 0 ∨ ∀ i, i ≠ 1 → i ≠ 7 →
    0 < -rimSgn 0 i * ffp a b h c e k s t (v17 a h s t 0) (v17 a h s t 1) (v17 a h s t 2) i
  hlam : 0 ≤ lam
  hmu : 0 ≤ mu
  h5 : 0 ≤ wB a b h c e k s t lam mu 2
  h8 : ffp a b h c e k s t (wB a b h c e k s t lam mu 0) (wB a b h c e k s t lam mu 1) (wB a b h c e k s t lam mu 2) 8 ≤ 0
  hne : 0 < wB a b h c e k s t lam mu 2 ∨
    ffp a b h c e k s t (wB a b h c e k s t lam mu 0) (wB a b h c e k s t lam mu 1) (wB a b h c e k s t lam mu 2) 8 < 0
  h7 : ffp a b h c e k s t (wB a b h c e k s t lam mu 0) (wB a b h c e k s t lam mu 1) (wB a b h c e k s t lam mu 2) 7 ≤ 0

/-- **Case B is impossible** on `RegionP1B`. -/
theorem caseB_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hs1 : 1 < s) (hL : h < a) {lam mu : ℝ}
    (R : RegionP1B a b h c e k s t lam mu) (hC : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0) (h20 : ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0) :
    False := by
  have r := row36' N hN ha2 hb0 L H R.hv
  have r17 : 0 ≤ mu * ⟪x 3 - x 4, Y N (v17 a h s t 0) (v17 a h s t 1) (v17 a h s t 2)⟫ := by
    rcases R.hv17 with h0 | hv
    · rw [h0, zero_mul]
    · exact mul_nonneg R.hmu (row17 N hN ha2 hb0 L hs1 hL hv)
  have d1 := diff_Y N L 2 0
  simp [rimCpt] at d1
  rw [← neg_sub (x 2) (x 0)] at d1
  have hB : 0 ≤ ⟪x 3 - x 4, Y N (a - c) (-e - b) (k - h)⟫ := by
    rw [show a - c = -c + a by ring, d1, inner_neg_right, real_inner_comm]; linarith
  have w0 : wB a b h c e k s t lam mu 0 = lam * (a - c) + v36 a b h c e k 0 + mu * v17 a h s t 0 := rfl
  have w1 : wB a b h c e k s t lam mu 1 = lam * (-e - b) + v36 a b h c e k 1 + mu * v17 a h s t 1 := rfl
  have w2 : wB a b h c e k s t lam mu 2 = lam * (k - h) + v36 a b h c e k 2 + mu * v17 a h s t 2 := rfl
  have hT : 0 ≤ ⟪x 3 - x 4, Y N (wB a b h c e k s t lam mu 0) (wB a b h c e k s t lam mu 1) (wB a b h c e k s t lam mu 2)⟫ := by
    have e1 : Y N (wB a b h c e k s t lam mu 0) (wB a b h c e k s t lam mu 1) (wB a b h c e k s t lam mu 2) =
        lam • Y N (a - c) (-e - b) (k - h) + Y N (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2) +
          mu • Y N (v17 a h s t 0) (v17 a h s t 1) (v17 a h s t 2) := by
      rw [w0, w1, w2]; unfold Y; module
    rw [e1, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonneg (add_nonneg (mul_nonneg R.hlam hB) r) r17
  exact absurd hT (not_le.2 (sep N hOB L H R.h5 R.h8 R.hne (mul_nonneg_of_nonpos_of_nonpos R.h7 hC)))

/-! ## Sorry #1b: the scalar step of case A off the tie (`q = 0`)

With `g = 1 + c - k`, `m = 1 - b - h`, `m1 = (1-b) g - (a-h) e`, `z = e + g - lam`, `S = s + t - 1`, `X7 = x0F7`, `X8 = x0F8`:
at `w = lam uA + v36` one has `F5 = m1 - h z`, `F8 = -X8 z`, `F7 = -(S m1 + z (X7 - S))` (identities, no `q`), so
`C4 <-> z > m1`, `h5 <-> z <= m1/h`, and `C5, h7` are affine in `z`, strictly positive at `z = m1`.  Hence `z = m1 + eta`, `eta` small. -/

end Minimality.H29.WallP1
