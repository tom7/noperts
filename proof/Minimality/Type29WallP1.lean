module

public import Minimality.Type29WallQ75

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
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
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

def m1d (a b h c e k : ℝ) : ℝ := (1 - b) * (1 + c - k) - (a - h) * e
def X7d (a b h s t : ℝ) : ℝ := t * a + (s - 1) * b - t * h + t
def X8d (a b h s t : ℝ) : ℝ := (1 - t) * a + s * (1 - b - h)

theorem wA_f8 (a b h c e k s t z : ℝ) :
    ffp a b h c e k s t (wA a b h c e k (e + (1 + c - k) - z) 0) (wA a b h c e k (e + (1 + c - k) - z) 1)
      (wA a b h c e k (e + (1 + c - k) - z) 2) 8 = -(X8d a b h s t * z) := by
  simp [ffp, wA, v36, X8d]; ring

theorem wA_f7 (a b h c e k s t z : ℝ) :
    ffp a b h c e k s t (wA a b h c e k (e + (1 + c - k) - z) 0) (wA a b h c e k (e + (1 + c - k) - z) 1)
      (wA a b h c e k (e + (1 + c - k) - z) 2) 7 =
    -((s + t - 1) * m1d a b h c e k + z * (X7d a b h s t - (s + t - 1))) := by
  simp [ffp, wA, v36, X7d, m1d]; ring

theorem wA_f5 (a b h c e k z : ℝ) :
    wA a b h c e k (e + (1 + c - k) - z) 2 = m1d a b h c e k - h * z := by
  simp [wA, v36, m1d]; ring

/-- One affine function, positive at `0`, stays nonnegative on a small interval. -/
theorem aff_small (p q : ℝ) (hp : 0 < p) : ∃ η, 0 < η ∧ ∀ x, 0 ≤ x → x ≤ η → 0 ≤ p + q * x := by
  refine ⟨p / (1 + |q|), div_pos hp (by positivity), fun x hx hxe => ?_⟩
  have h1 : x * (1 + |q|) ≤ p := by rwa [le_div_iff₀ (by positivity)] at hxe
  have h2 : -|q| ≤ q := neg_abs_le q
  nlinarith [mul_le_mul_of_nonneg_right h2 hx, abs_nonneg q]

/-- `RegionP1A` at `lam = e + g - z`, given the five scalar conditions on `z`. -/
theorem regionA_of_z {a b h c e k s t z : ℝ} (H : Cvx a b h c e k s t) (hs1 : 1 < s) (hk1 : k < 1) (hhk : h < k)
    (hq : a * (1 - k) = c * (1 - h)) (hV : h * (1 + c + e) < k * (1 + a - b)) (hA1 : 0 < 1 + a - b - h)
    (hD1 : (1 + c - k) * (1 - b - h) < a * e) (hm : 0 < m1d a b h c e k)
    (hz1 : m1d a b h c e k < z) (hz2 : 0 ≤ e + (1 + c - k) - z) (hz3 : 0 ≤ m1d a b h c e k - h * z)
    (hz4 : 0 ≤ (s + t - 1) * m1d a b h c e k + z * (X7d a b h s t - (s + t - 1)))
    (hz5 : 0 ≤ X7d a b h s t * ((s + t - 1) * (m1d a b h c e k - h * z) + X8d a b h s t * z) -
      ((s + t - 1) * m1d a b h c e k + z * (X7d a b h s t - (s + t - 1))) * ((s + t - 1) * (1 - h))) :
    RegionP1A a b h c e k s t (e + (1 + c - k) - z) := by
  have hs0 : 0 < s - 1 := sub_pos.2 hs1
  have hg : 0 < 1 + c - k := by linarith [H.hc]
  have hh1 : h < 1 := by linarith
  have hk0 : 0 < 1 - k := by linarith
  have hh0 : 0 < 1 - h := by linarith
  have hX8 : 0 < X8d a b h s t := by unfold X8d; linarith [H.x0F8]
  have hz0 : 0 < z := lt_trans hm hz1
  have hq0 : a * (1 - k) - c * (1 - h) = 0 := by linarith
  have hvD : 0 < a * e + (1 + c - k) * (b + h - 1) := by nlinarith
  have hK : 0 < k * a - h * c := H.x0F4
  have hkb : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have hnV : 0 < k * (1 + a - b) - h * (1 + c + e) := by linarith
  have hf4 : 0 < e * ((k * (1 + a - b) - h * (1 + c + e)) + m1d a b h c e k) :=
    mul_pos H.he (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show a * (1 - k) - c * (1 - h) = 0 from hq0, mul_zero, add_zero]
    exact mul_pos hs0 (add_pos (mul_pos H.hb hk0) (mul_pos H.he hh0))
  · have h1 : (s - 1) * ((1 + c - k) * (1 - b - h)) < (s - 1) * (a * e) := mul_lt_mul_of_pos_left hD1 hs0
    have h2 : a * ((s - 1) * e) < a * (t * (1 + c - k)) := mul_lt_mul_of_pos_left (by linarith [H.x2F7]) H.ha
    have h3 : (1 + c - k) * ((s - 1) * (1 - b - h)) < (1 + c - k) * (t * a) := by nlinarith
    have := lt_of_mul_lt_mul_left h3 hg.le
    linarith
  · intro i h3 h6
    fin_cases i
    · have e0 : ffp a b h c e k s t (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2) 0 * (h * k) =
          k * (k * b + h * e) * (a * m1d a b h c e k) + h * (k * a - h * c) * (e * ((k * (1 + a - b) - h * (1 + c + e)) + m1d a b h c e k)) +
          (a * e + (1 + c - k) * (b + h - 1)) * (k * a - h * c) * (k * b + h * e) := by
        simp [ffp, v36, m1d]; ring
      have p0 : 0 < ffp a b h c e k s t (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2) 0 * (h * k) := by
        rw [e0]
        exact add_pos (add_pos (mul_pos (mul_pos H.hk hkb) (mul_pos H.ha hm)) (mul_pos (mul_pos H.hh hK) hf4))
          (mul_pos (mul_pos hvD hK) hkb)
      have := (mul_pos_iff_of_pos_right (mul_pos H.hh H.hk)).1 p0
      simpa [sg1435] using this
    · have e1 : ffp a b h c e k s t (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2) 1 = a * m1d a b h c e k := by
        simp [ffp, v36, m1d]; ring
      simp [sg1435]; rw [e1]; exact mul_pos H.ha hm
    · have e2 : ffp a b h c e k s t (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2) 2 =
          a * (e + (1 + c - k)) * (b * (1 - k) + e * (1 - h)) + (a * e + (1 + c - k) * (b + h - 1)) * (a * e + b * c) := by
        simp [ffp, v36]; linear_combination (e * (a + 1 - b - h)) * hq
      simp [sg1435]; rw [e2]
      exact add_pos (mul_pos (mul_pos H.ha (by linarith [H.he])) (add_pos (mul_pos H.hb hk0) (mul_pos H.he hh0)))
        (mul_pos hvD (add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)))
    · exact absurd rfl h3
    · have e4 : ffp a b h c e k s t (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2) 4 =
          e * ((k * (1 + a - b) - h * (1 + c + e)) + m1d a b h c e k) := by
        simp [ffp, v36, m1d]; ring
      simp [sg1435]; rw [e4]; exact hf4
    · have e5 : ffp a b h c e k s t (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2) 5 =
          -(a * e + (1 + c - k) * (b + h - 1)) := by
        simp [ffp, v36]; ring
      simp [sg1435]; rw [e5]; linarith
    · exact absurd rfl h6
    · have e7 : ffp a b h c e k s t (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2) 7 =
          -((1 + a - b - h) * (t * (1 + c - k) - (s - 1) * e)) := by
        simp [ffp, v36]; ring
      simp [sg1435]; rw [e7]; nlinarith [mul_pos hA1 H.x2F7]
    · have e8 : ffp a b h c e k s t (v36 a b h c e k 0) (v36 a b h c e k 1) (v36 a b h c e k 2) 8 =
          -((e + (1 + c - k)) * X8d a b h s t) := by
        simp [ffp, v36, X8d]; ring
      simp [sg1435]; rw [e8]; nlinarith [mul_pos (by linarith [H.he] : 0 < e + (1 + c - k)) hX8]
  · exact hz2
  · rw [wA_f5]; exact hz3
  · rw [wA_f8]; have := mul_pos hX8 hz0; linarith
  · rw [wA_f7]; linarith
  · rw [wA_f7, wA_f8]
    have key := mul_pos (mul_pos hX8 (by linarith [H.ht] : 0 < s + t - 1)) (sub_pos.2 hz1)
    try unfold X8d at key
    unfold X8d X7d
    nlinarith only [key]
  · rw [wA_f7, wA_f8, wA_f5]
    unfold X8d X7d at hz5 ⊢
    nlinarith only [hz5]

/-- **Sorry #1b**: case A off the tie, `q = 0`: some `lam` gives `RegionP1A`.  Facts used: `Cvx`, `s > 1`, `t < 1`, `h < k < 1`,
`h < a`, `q = 0`, the class sign `V < 0` (`hV`), `t345_0` (`hA1`), `WallD1N` (`hD1`) and `m1 > 0` (`hm`, from `WallBN`
off the sub-case `m1 = 0`). -/
theorem p1A_lam {a b h c e k s t : ℝ} (H : Cvx a b h c e k s t) (hs1 : 1 < s) (hk1 : k < 1) (hhk : h < k)
    (hha : h < a) (hq : a * (1 - k) = c * (1 - h)) (hV : h * (1 + c + e) < k * (1 + a - b)) (hA1 : 0 < 1 + a - b - h)
    (hD1 : (1 + c - k) * (1 - b - h) < a * e) (hm : 0 < m1d a b h c e k) :
    ∃ lam, RegionP1A a b h c e k s t lam := by
  have hg : 0 < 1 + c - k := by linarith [H.hc]
  have hh1 : h < 1 := by linarith
  have hS : 0 < s + t - 1 := by linarith [H.ht]
  have hX7 : 0 < X7d a b h s t := by unfold X7d; linarith [H.x0F7]
  have hX8 : 0 < X8d a b h s t := by unfold X8d; linarith [H.x0F8]
  have hmg : m1d a b h c e k < e + (1 + c - k) := by
    unfold m1d; nlinarith [mul_pos H.hb hg, mul_pos (sub_pos.2 hha) H.he, H.he]
  obtain ⟨η1, hη1, hh1'⟩ := aff_small (e + (1 + c - k) - m1d a b h c e k) (-1) (by linarith)
  obtain ⟨η2, hη2, hh2'⟩ := aff_small (m1d a b h c e k * (1 - h)) (-h) (mul_pos hm (by linarith))
  obtain ⟨η3, hη3, hh3'⟩ := aff_small (m1d a b h c e k * X7d a b h s t) (X7d a b h s t - (s + t - 1)) (mul_pos hm hX7)
  obtain ⟨η4, hη4, hh4'⟩ := aff_small (m1d a b h c e k * X7d a b h s t * X8d a b h s t)
    (X7d a b h s t * (X8d a b h s t - (s + t - 1)) + (s + t - 1) ^ 2 * (1 - h)) (mul_pos (mul_pos hm hX7) hX8)
  set η := min (min η1 η2) (min η3 η4) with hη
  have hηp : 0 < η := lt_min (lt_min hη1 hη2) (lt_min hη3 hη4)
  have l1 : η ≤ η1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have l2 : η ≤ η2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have l3 : η ≤ η3 := le_trans (min_le_right _ _) (min_le_left _ _)
  have l4 : η ≤ η4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have g1 := hh1' η hηp.le l1
  have g2 := hh2' η hηp.le l2
  have g3 := hh3' η hηp.le l3
  have g4 := hh4' η hηp.le l4
  refine ⟨e + (1 + c - k) - (m1d a b h c e k + η), regionA_of_z (z := m1d a b h c e k + η) H hs1 hk1 hhk hq hV hA1 hD1 hm
    (by linarith) (by linarith) ?_ ?_ ?_⟩
  · nlinarith
  · nlinarith
  · unfold X7d X8d at *
    nlinarith

/-- `m1 >= 0` from the `WallBN` implication (guards `h (1+c) <= k a`, `u >= 0`); when a guard fails, `m1 > 0` strictly. -/
theorem m1_nonneg {a b h c e k s t : ℝ} (H : Cvx a b h c e k s t) (hs1 : 1 < s) (hk1 : k < 1)
    (hV : h * (1 + c + e) < k * (1 + a - b))
    (hWB : h * (1 + c) ≤ k * a → 0 ≤ (1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k)) →
      (1 + c - k) * (b - 1) + e * (a - h) ≤ 0) : 0 ≤ m1d a b h c e k := by
  have hg : 0 < 1 + c - k := by linarith [H.hc]
  unfold m1d
  by_cases g1 : h * (1 + c) ≤ k * a
  · by_cases g2 : 0 ≤ (1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k))
    · linarith [hWB g1 g2]
    · push Not at g2
      have : 0 < s * ((1 - b) * (1 + c - k) - (a - h) * e) := by
        nlinarith [mul_pos hg H.x0F8]
      have hs0 : 0 < s := by linarith
      exact le_of_lt ((mul_pos_iff_of_pos_left hs0).1 this)
  · push Not at g1
    have hk0 : 0 < k := H.hk
    have : 0 < k * ((1 - b) * (1 + c - k) - (a - h) * e) := by
      nlinarith [mul_pos hg (sub_pos.2 hV), mul_pos (by linarith [H.he] : 0 < e + (1 + c - k)) (sub_pos.2 g1)]
    exact le_of_lt ((mul_pos_iff_of_pos_left hk0).1 this)

/-- **Piece P1** (`q = 0`), reduced to the two certificates.  Root walls used: `WallsN`, `WallMHN`, `WallHAN`, `WallHKCN`;
`WallBN` and `WallD1N` are carried for the open scalar step (they are what the census needs for `RegionP1A`). -/
theorem openP1_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N) (ht : N.t < 1)
    (hq : -N.a0 * (1 - N.h2) = -N.a2 * (1 - N.h0))
    (hWs : Chamber.WallsN N) (hWM : ChamberMH.WallMHN N) (hWA : ChamberHA.WallHAN N) (hHKC : WallA185.WallHKCN N)
    (hWB : ChamberB.WallBN N) (hD1 : TieD1.WallD1N N)
    (hM1Q0 : 1 < N.s → N.h0 < N.h2 → N.h2 < 1 → N.t * -N.a2 ≠ N.s * -N.b2 →
      (1 - N.b0) * (1 + -N.a2 - N.h2) = (-N.a0 - N.h0) * -N.b2 → False) :
    False := by
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have H := cvx_of N hD.ha2 hD.hb0
  have ER := edgeTieResid N hN hD
  have hqle : -N.a0 * (1 - N.h2) ≤ -N.a2 * (1 - N.h0) := hq.le
  have hhk : N.h0 < N.h2 := by
    by_contra hk
    push Not at hk
    rcases ER.h20 hk with ⟨hg, -⟩ | hh
    · unfold g5 at hg; linarith
    · exact hHKC hh
  have hha : N.h0 < -N.a0 := hWA.ha hqle hhk
  have hMM : N.b0 * N.h2 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 := by
    by_cases hs1 : N.s < 1
    · exact hWA.hM hs1 hqle hhk
    · exact hWM (le_of_not_gt hs1) hqle hhk
  have hJ : -N.a0 * (N.h2 - 1) ≤ N.h0 * -N.a2 := by linarith [hq, hD.ha2]
  have hs : 1 < N.s := hWs.hs hha hMM (by linarith only [hJ]) hqle
  rcases cases34 N hN hD.hOB hha (by nlinarith [hMM]) with ⟨hC, h05⟩ | ⟨hC, h20⟩
  · by_cases hRA : ∃ lam, RegionP1A (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t lam
    · obtain ⟨lam, R⟩ := hRA
      exact caseA_false N hN hD.hOB hD.ha2 hD.hb0 L H hs ht R h05
    · by_cases htie : N.t * -N.a2 = N.s * -N.b2
      · -- OPEN: the sub-tie `t c = s e` (`WallBN` silent; `RegionP1A` fails on most tie shapes; the full rim Gram LP closes them)
        sorry
      · -- OFF the tie (sorry #1b): `RegionP1A` exists by `p1A_lam`, except at the exact tie `m1 = 0`
        exfalso
        have hh1 := Minimality.SlabH0.h0_le_one N hN hD
        have hq' : -N.a0 * (1 - N.h2) = -N.a2 * (1 - N.h0) := hq
        have hk1 : N.h2 < 1 := by
          rcases hh1.lt_or_eq with hlt | heq
          · have h1 : 0 < -N.a2 * (1 - N.h0) := mul_pos H.hc (sub_pos.2 hlt)
            by_contra hk
            push Not at hk
            nlinarith [mul_nonneg H.ha.le (sub_nonneg.2 hk)]
          · rw [heq] at hhk
            rw [heq, sub_self, mul_zero] at hq'
            nlinarith [mul_pos H.ha (sub_pos.2 hhk)]
        have hV : N.h0 * (1 + -N.a2 + -N.b2) < N.h2 * (1 + -N.a0 - N.b0) := by
          have := hD.hV
          unfold NF29.V at this
          linarith
        have hA1 : 0 < 1 + -N.a0 - N.b0 - N.h0 := by linarith [N.t345_0]
        have hDD := hD1 hs hk1
        have hWB' := hWB hs hqle hhk (by nlinarith [mul_pos H.hh H.hc, mul_pos H.ha (sub_pos.2 hk1)]) htie
        have hm0 := m1_nonneg H hs hk1 hV hWB'.2
        rcases hm0.eq_or_lt with hz | hpos
        · -- the exact tie `m1 = 0`: `M1Q0.m1q0_false` (supplied by the caller as `hM1Q0`)
          refine hM1Q0 hs hhk hk1 htie ?_
          unfold m1d at hz
          linarith only [hz]
        · exact hRA (p1A_lam H hs hk1 hhk hha hq' hV hA1 hDD hpos)
  · by_cases hRB : ∃ lam mu, RegionP1B (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t lam mu
    · obtain ⟨lam, mu, R⟩ := hRB
      exact caseB_false N hN hD.hOB hD.ha2 hD.hb0 L H hs hha R hC h20
    · -- OPEN: case B off `RegionP1B` (about 5 % of the sampled case-B shapes; needs more rim rows, see REPORT.md)
      sorry

end Minimality.H29.WallP1
