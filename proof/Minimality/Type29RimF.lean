module

public import Minimality.Type29RimE

/-!
# Type 29: the rim 02465 at the line of 1456 and 234, without the view `vW`

`w3_false` used the failure at `vW` (hypothesis `K3`).  Here the three statements of `RimV.modesV` at the line of 1456 and 234 follow from three rows:
`⟪x2 - x1, x1 - x4⟫ ≥ 0` (rim 1235 at the edge 14), and the row 1, 4 of the rim 0143 at the line of 023 and 346, used once as it is and once as `⟪x1 - x4, x4 - x6⟫ ≥ 0`.
Letters: `U = x3 - x6`, `B = x4 - x6`, `C = x5 - x6`, `(s + t - 1) Yw = al B + be C`, `X' = s k - (1 - t) c - s e`, `G = t (k - c) - (1 - s) e`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.RimF
open Minimality.H29.Edge34 Minimality.H29.RimV

/-- `z4 ≤ z2` at `Yw`: the elimination, with a multiplier `l` of the row at the edge 14. -/
theorem elim24 {σ k u t al be X G l UB UC BB BC CC : ℝ} (hσ : 0 < σ) (hk : 0 < k) (hu : 0 < u) (r : u * be ≤ t * al)
    (h1 : al ≤ u * l) (m : 0 ≤ (u - X) * al + l * X * u) (hbc : u * ((u - X) * be + be * al + l * (X * t + G * u)) ≤ t * ((u - X) * al + l * X * u))
    (hcc : 0 < be * be + l * G * t) (ht : 0 < t) (hUB : UB ≤ 0) (hUC : UC ≤ 0) (hBC : BC ≤ 0) (hCC : 0 < CC)
    (hl : 0 ≤ l) (E : 0 ≤ σ * k * (u * UB + t * UC) - X * (u * BB + t * BC) - G * (u * BC + t * CC)) (hD : 0 ≤ u * BB + t * BC)
    (q : σ * k * (al * UB + be * UC) + (u - X) * al * BB + ((u - X) * be + be * al) * BC + be * be * CC ≤ 0) : False := by
  have h2 : 0 ≤ t * l - be := by
    refine nonneg_of_mul_nonneg_right ?_ hu
    linarith [mul_nonneg ht.le (sub_nonneg.2 h1)]
  have p1 := mul_nonneg hu.le (mul_nonneg hl E)
  have p2 := mul_nonneg m hD
  have p3 := mul_nonneg (mul_nonneg (mul_pos hu (mul_pos hσ hk)).le (sub_nonneg.2 h1)) (neg_nonneg.2 hUB)
  have p4 := mul_nonneg (mul_nonneg (mul_pos hu (mul_pos hσ hk)).le h2) (neg_nonneg.2 hUC)
  have p5 := mul_nonneg (sub_nonneg.2 hbc) (neg_nonneg.2 hBC)
  have p6 := mul_pos hu (mul_pos hcc hCC)
  have p7 := mul_nonneg hu.le (neg_nonneg.2 q)
  linarith

/-- `z5 ≤ z0` or `z5 ≤ z6` fails at `Yw`: the elimination. -/
theorem elim50 {σ h u t al be A D4 T w UB UC BB BC CC : ℝ} (hσ : 0 < σ) (hh : 0 < h) (hu : 0 < u) (hal : 0 < al) (hA : 0 < A) (r : u * be < t * al)
    (hD4 : D4 ≤ 0) (hw : w < 0) (hc : σ * h * T + A * w < 0) (hUC : UC ≤ 0) (hBC : BC ≤ 0) (hBB : 0 < BB)
    (y1 : 0 ≤ -w * (u * UB + t * UC) + T * (u * BB + t * BC)) (hD : 0 ≤ u * BB + t * BC) (hC : 0 ≤ al * BC + be * CC)
    (q : 0 ≤ -(σ * h) * (al * UB + be * UC) - A * (al * BB + be * BC) + D4 * (al * BC + be * CC)) : False := by
  have hσh := mul_pos hσ hh
  have hw' := neg_pos.2 hw
  have p1 := mul_nonneg (mul_pos hσh hal).le y1
  have p2 := mul_nonneg (mul_pos hw' hu).le q
  have p3 := mul_nonneg (mul_pos hw' hu).le (mul_nonneg (neg_nonneg.2 hD4) hC)
  have p4 := mul_nonneg (mul_nonneg (mul_pos hw' hσh).le (sub_pos.2 r).le) (neg_nonneg.2 hUC)
  have p5 := mul_nonneg (mul_nonneg (neg_pos.2 hc).le hal.le) hD
  have p6 := mul_nonneg (mul_nonneg (mul_pos hw' hA).le (sub_pos.2 r).le) (neg_nonneg.2 hBC)
  rcases eq_or_lt_of_le hBC with hb | hb
  · rw [hb] at p1 p2 p3 p5 p6
    have p7 := mul_pos (mul_pos (neg_pos.2 hc) hal) (mul_pos hu hBB)
    linarith
  · have p7 := mul_pos (mul_pos (mul_pos hw' hA) (sub_pos.2 r)) (neg_pos.2 hb)
    linarith

section geom
variable {x : Fin 7 → ℝ³}

/-- **Region W7**: `h c < a (k - 1)`, the edge 14 in the cone of 1235 (`hp`, `hn`), the line of 023 and 346 in the cone of 0143 (`hF0`, `hF4`), and the signs of the remaining coefficients. -/
structure RegionW7 (a b h c e k s t : ℝ) : Prop where
  hJ : h * c < a * (k - 1)
  hp : 0 < b * (1 - k) + e * (1 - h)
  hn : b + h < 1
  hs1 : 1 ≤ s
  hF0 : t * (1 + c - k) - (s - 1) * e < t * a + (s - 1) * b - t * h + t
  hF4 : 0 < k * (t * ((a * e + b * c) + (b * (1 - k) + e * (1 - h)))) +
    e * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))
  hD4 : (1 - b) * (s - 1) ≤ (a - h) * t
  hT : (s + t - 1) * h * (s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c)) +
    ((1 - t) * a - s * b - s * h + s) * ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))) < 0
  hl : ∃ l, (1 - t) * (1 + c - k) + s * e ≤ (1 - t) * l ∧
    0 ≤ ((1 - t) - (s * k - (1 - t) * c - s * e)) * ((1 - t) * (1 + c - k) + s * e) + l * (s * k - (1 - t) * c - s * e) * (1 - t) ∧
    (1 - t) * (((1 - t) - (s * k - (1 - t) * c - s * e)) * (t * (1 + c - k) - (s - 1) * e) +
      (t * (1 + c - k) - (s - 1) * e) * ((1 - t) * (1 + c - k) + s * e) +
      l * ((s * k - (1 - t) * c - s * e) * t + (t * (k - c) - (1 - s) * e) * (1 - t))) ≤
      t * (((1 - t) - (s * k - (1 - t) * c - s * e)) * ((1 - t) * (1 + c - k) + s * e) + l * (s * k - (1 - t) * c - s * e) * (1 - t)) ∧
    0 < (t * (1 + c - k) - (s - 1) * e) * (t * (1 + c - k) - (s - 1) * e) + l * (t * (k - c) - (1 - s) * e) * t

theorem w7_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hg : k ≤ 1 + c) (hb : b - 1 < a - h)
    (T6 : 0 < s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c))
    (R : RegionW7 a b h c e k s t) : False := by
  obtain ⟨hJ, hp, hn, hs1, hF0, hF4, hD4, hT, l, l1, l2, l3, l4⟩ := R
  have ha := H.ha
  have hc := H.hc
  have he := H.he
  have hh := H.hh
  have hs := H.hs
  have ht := H.ht
  have hk0 := H.hk
  have ht0 : 0 < 1 - t := sub_pos.2 ht1
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hhc := mul_pos hh hc
  have hch := mul_nonneg hc.le (sub_nonneg.2 h1)
  have hk1 : 1 < k := by
    by_contra hk
    push Not at hk
    linarith [mul_nonneg ha.le (sub_nonneg.2 hk)]
  have hL : h < a := by
    have p := mul_le_mul_of_nonneg_left (by linarith : k - 1 ≤ c) ha.le
    exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hJ p) hc.le
  have hZ := H.x0F4
  have hH : 0 < k * b + h * e := add_pos (mul_pos hk0 H.hb) (mul_pos hh he)
  have hD := Triangle.D3_neg H hL h1 hb hJ.le
  have hr2 : (s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) < 0 := by
    have hal := H.x0F8
    by_contra hcon
    push Not at hcon
    linarith [mul_pos (mul_pos hsg hh) T6, mul_nonneg hal.le hcon]
  have r0 := row_Dr N hN ha2 hb0 L H hD hr2 T6 hF0 hF4
  have hDB := row_D N hN hOB ha2 hb0 L H ht1 hD hr2 T6 hF0 hF4
  have r14 : 0 ≤ ⟪x 2 - x 1, Y N 1 0 0⟫ := by
    have r := row_gen N hN ha2 hb0 L 1 (v := ![1, 0, 0]) (d := ![0, 0, -1]) (fun i => by
      fin_cases i
      · left; simp [rimSgn, ffp]; linarith
      · left; simp [rimSgn, ffp]; exact hh
      · left; simp [rimSgn, ffp]; linarith
      · left; simp [rimSgn, ffp]; linarith
      · right; constructor <;> simp [rimSgn, ffp]; exact he
      · right; constructor <;> simp [rimSgn, ffp]
      · left; simp [rimSgn, ffp]; exact he
      · left; simp [rimSgn, ffp]; exact ht
      · left; simp [rimSgn, ffp]; exact ht1) 0
    simpa [rimPair] using r
  have hg0 : 0 ≤ 1 + c - k := by linarith
  -- the rim 02465 at `w`
  have hm := modesV N hN L (v := ![1 + c - k, e, 0]) (d := ![0, 0, 1]) (fun i => by
    have p0 := mul_nonneg hH.le hg0
    have p0' := mul_pos hZ he
    have p1 := mul_nonneg hh.le hg0
    have p2 := mul_pos (sub_pos.2 hk1) H.x4F2
    have p3 := mul_pos (sub_pos.2 hk1) (by linarith : 0 < a + 1 - b - h)
    have p3' := H.x2F3
    have p4 := mul_pos hk0 he
    have p7 := H.x2F7
    have p8 := mul_nonneg (sub_pos.2 ht1).le hg0
    have p8' := mul_pos hs he
    fin_cases i
    · left; simp [upV, ffp]; linarith
    · right; constructor
      · simp [upV, ffp]; linarith
      · simp [upV, ffp]; exact ha
    · left; simp [upV, ffp]; linarith
    · left; simp [upV, ffp]; linarith
    · left; simp [upV, ffp]; linarith
    · right; constructor <;> simp [upV, ffp]
    · right; constructor
      · refine le_of_eq ?_; simp [upV, ffp]; ring
      · simp [upV, ffp]; exact he
    · left; simp [upV, ffp]; linarith
    · left; simp [upV, ffp]; linarith)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hm
  have hYw : (s + t - 1) • Y N (1 + c - k) e 0 = ((1 - t) * (1 + c - k) + s * e) • (x 4 - x 6) + (t * (1 + c - k) - (s - 1) * e) • (x 5 - x 6) := by
    have hY := frame_Y N L (1 + c - k) e 0
    have e8 : ffp a b h c e k s t (1 + c - k) e 0 8 = -((1 - t) * (1 + c - k) + s * e) := by simp [ffp]; ring
    have e7 : ffp a b h c e k s t (1 + c - k) e 0 7 = -(t * (1 + c - k) - (s - 1) * e) := by simp [ffp]; ring
    rw [e8, e7, mul_zero, zero_smul, zero_add] at hY
    rw [hY]; module
  have hYr : Y N (-(t * (a * (1 - k) - c * (1 - h))) + (a * e + b * c) * (s - 1)) (t * ((a * e + b * c) + (b * (1 - k) + e * (1 - h))))
      ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))) =
      (-((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))) • (x 3 - x 6) +
      (s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c)) • (x 4 - x 6) := by
    have hY := frame_Y N L (-(t * (a * (1 - k) - c * (1 - h))) + (a * e + b * c) * (s - 1)) (t * ((a * e + b * c) + (b * (1 - k) + e * (1 - h))))
      ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)))
    have e8 : ffp a b h c e k s t (-(t * (a * (1 - k) - c * (1 - h))) + (a * e + b * c) * (s - 1)) (t * ((a * e + b * c) + (b * (1 - k) + e * (1 - h))))
      ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))) 8 =
      -((s + t - 1) * (s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c))) := by simp [ffp]; ring
    have e7 : ffp a b h c e k s t (-(t * (a * (1 - k) - c * (1 - h))) + (a * e + b * c) * (s - 1)) (t * ((a * e + b * c) + (b * (1 - k) + e * (1 - h))))
      ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))) 7 = 0 := by simp [ffp]; ring
    rw [e8, e7] at hY
    refine smul_right_injective _ hsg.ne' ?_
    beta_reduce
    rw [hY]; module
  rw [hYr] at r0
  obtain ⟨Yw, hYwd⟩ : ∃ Yw, Yw = Y N (1 + c - k) e 0 := ⟨_, rfl⟩
  rw [← hYwd] at hYw hm
  have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
  have h2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by simpa [rimCpt] using coord N L 2
  have h0 : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by simpa [rimCpt] using coord N L 0
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by rw [← h6]; abel
  have v14 : (s + t - 1) • (x 1 - x 4) = (1 - t) • (x 4 - x 6) + t • (x 5 - x 6) := by
    rw [h46, h56, show x 1 - x 4 = -(x 4 - x 1) by abel]; module
  have v21 : (s + t - 1) • (x 2 - x 1) = ((s + t - 1) * k) • (x 3 - x 6) + (-(s * k - (1 - t) * c - s * e)) • (x 4 - x 6) +
      (-(t * (k - c) - (1 - s) * e)) • (x 5 - x 6) := by
    rw [h36, h46, h56, h2]; module
  have v24 : (s + t - 1) • (x 2 - x 4) = ((s + t - 1) * k) • (x 3 - x 6) + ((1 - t) - (s * k - (1 - t) * c - s * e)) • (x 4 - x 6) +
      (t * (1 + c - k) - (s - 1) * e) • (x 5 - x 6) := by
    rw [h36, h46, h56, show x 2 - x 4 = (x 2 - x 1) - (x 4 - x 1) by abel, h2]; module
  have v50 : (s + t - 1) • (x 5 - x 0) = (-((s + t - 1) * h)) • (x 3 - x 6) + (-((1 - t) * a - s * b - s * h + s)) • (x 4 - x 6) +
      ((1 - b) * (s - 1) - (a - h) * t) • (x 5 - x 6) := by
    rw [h36, h46, h56, show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, h0]; module
  obtain ⟨hUB, hUC, hBC⟩ := hOB
  have hBB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hCC : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hs2 := mul_pos hsg hsg
  have rw1 : (1 - t) * (t * (1 + c - k) - (s - 1) * e) < t * ((1 - t) * (1 + c - k) + s * e) := by linarith [mul_pos he hsg]
  have hal0 : 0 < (1 - t) * (1 + c - k) + s * e := by linarith [mul_nonneg ht0.le hg0, mul_pos hs he]
  have hl0 : 0 ≤ l := nonneg_of_mul_nonneg_right (hal0.le.trans l1) ht0
  -- the rows in the frame
  have E : 0 ≤ (s + t - 1) * k * ((1 - t) * ⟪x 3 - x 6, x 4 - x 6⟫ + t * ⟪x 3 - x 6, x 5 - x 6⟫) -
      (s * k - (1 - t) * c - s * e) * ((1 - t) * ⟪x 4 - x 6, x 4 - x 6⟫ + t * ⟪x 4 - x 6, x 5 - x 6⟫) -
      (t * (k - c) - (1 - s) * e) * ((1 - t) * ⟪x 4 - x 6, x 5 - x 6⟫ + t * ⟪x 5 - x 6, x 5 - x 6⟫) := by
    have p := mul_nonneg hs2.le r14
    have e1 : (s + t - 1) * (s + t - 1) * ⟪x 2 - x 1, Y N 1 0 0⟫ = ⟪(s + t - 1) • (x 2 - x 1), (s + t - 1) • (x 1 - x 4)⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right, show Y N 1 0 0 = x 1 - x 4 by unfold Y; module]; ring
    rw [e1, v21, v14] at p
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at p
    rw [real_inner_comm (x 4 - x 6) (x 5 - x 6)] at p
    linarith
  have y1 : 0 ≤ -((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))) *
        ((1 - t) * ⟪x 3 - x 6, x 4 - x 6⟫ + t * ⟪x 3 - x 6, x 5 - x 6⟫) +
      (s * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h)) + (a * e + b * c)) *
        ((1 - t) * ⟪x 4 - x 6, x 4 - x 6⟫ + t * ⟪x 4 - x 6, x 5 - x 6⟫) := by
    have p := mul_nonneg hsg.le r0
    rw [← real_inner_smul_left, v14] at p
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at p
    rw [real_inner_comm (x 3 - x 6) (x 4 - x 6), real_inner_comm (x 3 - x 6) (x 5 - x 6), real_inner_comm (x 4 - x 6) (x 5 - x 6)] at p
    linarith
  have gw : ∀ z : ℝ³, (s + t - 1) * ⟪z, Yw⟫ = ((1 - t) * (1 + c - k) + s * e) * ⟪z, x 4 - x 6⟫ + (t * (1 + c - k) - (s - 1) * e) * ⟪z, x 5 - x 6⟫ := by
    intro z
    rw [← real_inner_smul_right, hYw, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rcases hm with hm | hm | ⟨hm, hm'⟩
  · have p : ⟪x 4 - x 6, Yw⟫ ≤ 0 := by rw [inner_sub_left]; linarith
    have p1 := mul_nonneg ht.le (mul_nonneg hsg.le (neg_nonneg.2 p))
    have p2 := gw (x 4 - x 6)
    have p3 := mul_nonneg H.x2F7.le hDB
    have p4 := mul_pos (sub_pos.2 rw1) hBB
    have p5 : t * ((s + t - 1) * ⟪x 4 - x 6, Yw⟫) ≤ 0 := by linarith
    rw [p2] at p5
    linarith
  · have p : ⟪x 2 - x 4, Yw⟫ ≤ 0 := by rw [inner_sub_left]; linarith
    have p1 := mul_nonneg hs2.le (neg_nonneg.2 p)
    have e1 : (s + t - 1) * (s + t - 1) * ⟪x 2 - x 4, Yw⟫ = ⟪(s + t - 1) • (x 2 - x 4), (s + t - 1) • Yw⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [v24, hYw] at e1
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at e1
    rw [real_inner_comm (x 4 - x 6) (x 5 - x 6)] at e1
    exact elim24 hsg hk0 ht0 rw1.le l1 l2 l3 l4 ht hUB hUC hBC hCC hl0 E hDB (by linarith)
  · have p : 0 ≤ ⟪x 5 - x 0, Yw⟫ := by rw [inner_sub_left]; linarith
    have p' : 0 ≤ ⟪x 5 - x 6, Yw⟫ := by rw [inner_sub_left]; linarith
    have p1 := mul_nonneg hs2.le p
    have p2 := mul_nonneg hsg.le p'
    rw [gw, real_inner_comm (x 4 - x 6) (x 5 - x 6)] at p2
    have e1 : (s + t - 1) * (s + t - 1) * ⟪x 5 - x 0, Yw⟫ = ⟪(s + t - 1) • (x 5 - x 0), (s + t - 1) • Yw⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    rw [e1, v50, hYw] at p1
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at p1
    rw [real_inner_comm (x 4 - x 6) (x 5 - x 6)] at p1
    exact elim50 hsg hh ht0 hal0 H.x0F8 rw1 (by linarith : (1 - b) * (s - 1) - (a - h) * t ≤ 0) hr2 hT hUC hBC hBB y1 hDB p2 (by linarith)

/-- `RegionW7` in the letters of the normal form. -/
def RegionW7N (N : NF29 x) : Prop := RegionW7 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionW7_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (ht1 : N.t < 1) (h1 : N.h0 ≤ 1) (hg : N.a2 + N.h2 ≤ 1) (R : RegionW7N N) : False := by
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have i1 := inside N L (i := 2) (j := 3) (p := 6) (by decide) (by decide)
  simp [ffp, rimCpt] at i1
  exact w7_false N hN hOB ha2 hb0 L (cvx_of N ha2 hb0) ht1 h1 (by linarith) (by linarith [N.t345_0]) (by linarith) R

end geom

/-- The open statement `RimE.StageGOpen29Q9` with one more hypothesis, the negation of `RegionW7N`. -/
def StageGOpen29Q10 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RegionW7N N → False

theorem stageGOpen29Q9_of_Q10 (hQ : StageGOpen29Q10) : RimE.StageGOpen29Q9 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6
    (fun R => regionW7_false N hI hD.ha2 hD.hb0 hD.hOB ht (Minimality.SlabH0.h0_le_one N hI hD) ha R)

end Minimality.H29.RimF
