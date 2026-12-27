module

public import Minimality.LeafBUV
public import Minimality.LeafBWalls
public import Minimality.LeafBB2
public import Minimality.LeafBUV10
public import Minimality.LeafBFoot

@[expose] public section
set_option autoImplicit false

/-!
# P11core: the shape-only scalar core of the double-failure case

Pure-real lemmas; `Sh` carries the normalised shape data; `core` is the multiplicative endpoint
contradiction (several endpoint bounds, then their product).
-/

namespace Minimality.LeafB.P11core

set_option maxHeartbeats 1000000

structure Sh (A0 B0 x y H4 H5 Q R Ga Gb W : ℝ) : Prop where
  hA0 : 0 ≤ A0
  hA1 : A0 < 1
  hB0 : 0 ≤ B0
  hB1 : B0 < 1
  hQ0 : 0 < Q
  hQ1 : Q < 1
  hR0 : 0 < R
  hR1 : R < 1
  hGa : Ga * (1 - B0) = 1 - A0
  hGb : Gb * (1 - A0) = 1 - B0
  hW : W * ((1 - A0) * (1 - B0)) = (1 - R) * (1 - B0) + (1 - Q) * (1 - A0)
  hH4 : 0 ≤ H4
  hH4w : H4 < W - 1
  hH5 : 0 ≤ H5
  hH5w : H5 < W - 1
  hu : x - (1 - x) * H4 ≤ R
  hv : y - (1 - y) * H5 ≤ Q
  hxA : A0 ≤ x
  hyB : B0 ≤ y
  hxy : (x + y) * W ≤ W - 1

variable {A0 B0 x y H4 H5 Q R Ga Gb W : ℝ}

theorem Sh.mirror (h : Sh A0 B0 x y H4 H5 Q R Ga Gb W) : Sh B0 A0 y x H5 H4 R Q Gb Ga W :=
  ⟨h.hB0, h.hB1, h.hA0, h.hA1, h.hR0, h.hR1, h.hQ0, h.hQ1, h.hGb, h.hGa, by linear_combination h.hW,
    h.hH5, h.hH5w, h.hH4, h.hH4w, h.hv, h.hu, h.hyB, h.hxA, by linarith [h.hxy]⟩

private theorem Sh.W1 (h : Sh A0 B0 x y H4 H5 Q R Ga Gb W) : 1 < W := by linarith [h.hH4, h.hH4w]

private theorem Sh.ya (h : Sh A0 B0 x y H4 H5 Q R Ga Gb W) : y < 1 - x := by
  have := h.W1
  nlinarith [h.hxy]

theorem Sh.x1 (h : Sh A0 B0 x y H4 H5 Q R Ga Gb W) : x < 1 := by
  have := h.ya; linarith [h.hyB, h.hB0]

private theorem Sh.y1 (h : Sh A0 B0 x y H4 H5 Q R Ga Gb W) : y < 1 := h.mirror.x1

private theorem Sh.Gapos (h : Sh A0 B0 x y H4 H5 Q R Ga Gb W) : 0 < Ga := by
  have h1 : 0 < 1 - B0 := by linarith [h.hB1]
  have h2 : 0 < 1 - A0 := by linarith [h.hA1]
  have := h.hGa
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg (neg_nonneg.2 hn) h1.le]

private theorem Sh.GaGb (h : Sh A0 B0 x y H4 H5 Q R Ga Gb W) : Ga * Gb = 1 := by
  have h2 : 0 < 1 - A0 := by linarith [h.hA1]
  apply mul_right_cancel₀ h2.ne'
  linear_combination Ga * h.hGb + h.hGa

private theorem Sh.hWs (h : Sh A0 B0 x y H4 H5 Q R Ga Gb W) : W * (1 - A0) = (1 - R) + Ga * (1 - Q) := by
  have h1 : 0 < 1 - B0 := by linarith [h.hB1]
  apply mul_right_cancel₀ h1.ne'
  linear_combination h.hW - (1 - Q) * h.hGa

/-- `L = (x-A0)(1+H4)/Ga`: `0 <= L < 1 - Q`. -/
theorem L_facts (h : Sh A0 B0 x y H4 H5 Q R Ga Gb W) {L : ℝ} (hL : L * Ga = (x - A0) * (1 + H4)) :
    0 ≤ L ∧ L < 1 - Q := by
  have hGa := h.Gapos
  have hW1 := h.W1
  have hxy := h.hxy
  have h0 : 0 ≤ L := by
    have : 0 ≤ L * Ga := by
      rw [hL]; exact mul_nonneg (sub_nonneg.2 h.hxA) (by linarith [h.hH4])
    exact (mul_nonneg_iff_of_pos_right hGa).1 this
  refine ⟨h0, ?_⟩
  have key : W * (x - A0) < Ga * (1 - Q) := by
    have := h.hWs
    linarith only [hxy, this, mul_nonneg (h.hyB.trans' h.hB0) (by linarith : (0:ℝ) ≤ W), h.hR0]
  have h1H : 0 < 1 + H4 := by linarith [h.hH4]
  have k1 : Ga * (W * L) < Ga * ((1 - Q) * (1 + H4)) := by
    have e : W * (L * Ga) = W * ((x - A0) * (1 + H4)) := by rw [hL]
    linarith only [e, mul_pos (sub_pos.2 key) h1H]
  have k2 : W * L < (1 - Q) * (1 + H4) := lt_of_mul_lt_mul_left k1 hGa.le
  have k3 : (1 + H4) * L ≤ W * L := mul_le_mul_of_nonneg_right (by linarith [h.hH4w]) h0
  by_contra hn; push Not at hn
  linarith only [k2, k3, mul_le_mul_of_nonneg_right hn h1H.le]

/-- the endpoint error bounds -/
theorem eps_facts (h : Sh A0 B0 x y H4 H5 Q R Ga Gb W) {M ε : ℝ}
    (hM : M * Gb = (y - B0) * (1 + H5)) (hε : ε * (1 + H5 - M) = W * x * M) :
    0 ≤ ε ∧ ε < 1 / 2 ∧ ε < 1 - x ∧ ε ≤ (1 + H4) * M := by
  obtain ⟨hM0, hM1⟩ := L_facts h.mirror hM
  have hGa := h.Gapos
  have hW1 := h.W1
  have hGG := h.GaGb
  have hx1 := h.x1
  have hy1 := h.y1
  have hya := h.ya
  have hA1 : 0 < 1 - A0 := by linarith [h.hA1]
  have hB1 : 0 < 1 - B0 := by linarith [h.hB1]
  have hx0 : 0 ≤ x := h.hxA.trans' h.hA0
  have hy0 : 0 ≤ y := h.hyB.trans' h.hB0
  have hMk : M = Ga * (y - B0) * (1 + H5) := by
    have : M * (Gb * Ga) = (y - B0) * (1 + H5) * Ga := by rw [← mul_assoc, hM]
    rw [mul_comm Gb Ga, hGG] at this
    linarith
  have hD : 0 < 1 + H5 - M := by linarith [h.hH5, h.hR0]
  have he0 : 0 ≤ ε := by
    have : 0 ≤ ε * (1 + H5 - M) := by rw [hε]; exact mul_nonneg (mul_nonneg (by linarith) hx0) hM0
    exact (mul_nonneg_iff_of_pos_right hD).1 this
  -- kappa <= y
  have hκy : Ga * (y - B0) ≤ y := by
    have e : Ga * (y - B0) * (1 - B0) = (1 - A0) * (y - B0) := by linear_combination (y - B0) * h.hGa
    have : 0 ≤ (y - Ga * (y - B0)) * (1 - B0) := by
      linarith only [e, mul_nonneg h.hB0 (by linarith : (0:ℝ) ≤ 1 - y), mul_nonneg h.hA0 (sub_nonneg.2 h.hyB)]
    have := (mul_nonneg_iff_of_pos_right hB1).1 this
    linarith
  have hMy : M ≤ (1 + H5) * y := by
    rw [hMk]; linarith only [mul_le_mul_of_nonneg_right hκy (by linarith [h.hH5] : (0:ℝ) ≤ 1 + H5)]
  -- (a)
  have ka : W * x * (1 - A0) ≤ (1 - R) * (1 - y) := by
    have e1 := h.hWs
    have h2 : Ga * (1 - Q) * (1 - y) ≤ 1 - A0 := by
      have : Ga * (1 - Q) * (1 - y) ≤ Ga * (1 - B0) := by
        have : (1 - Q) * (1 - y) ≤ 1 - B0 := by
          linarith only [mul_nonneg h.hQ0.le (by linarith : (0:ℝ) ≤ 1 - y), h.hyB]
        linarith only [mul_le_mul_of_nonneg_left this hGa.le]
      linarith only [this, h.hGa]
    linarith only [congrArg ((1 - y) * ·) e1, h2, mul_nonneg (by linarith only [h.hxy] : 0 ≤ W * (1 - y) - 1 - W * x) hA1.le]
  -- (b)
  have kb : ε * (1 - A0) * (1 + H5) ≤ (1 - R) * M := by
    have h1 : ε * (1 - A0) * ((1 + H5) * (1 - y)) ≤ (1 - R) * M * (1 - y) := by
      have : ε * (1 - A0) * ((1 + H5) * (1 - y)) ≤ ε * (1 - A0) * (1 + H5 - M) :=
        mul_le_mul_of_nonneg_left (by linarith only [hMy]) (mul_nonneg he0 hA1.le)
      have e2 : ε * (1 - A0) * (1 + H5 - M) = W * x * (1 - A0) * M := by linear_combination (1 - A0) * hε
      linarith only [this, e2, mul_le_mul_of_nonneg_right ka hM0]
    have hy : 0 < 1 - y := by linarith
    have : ε * (1 - A0) * (1 + H5) * (1 - y) ≤ (1 - R) * M * (1 - y) := by linarith only [h1]
    exact le_of_mul_le_mul_right this hy
  have hRx : 1 - R ≤ (1 - x) * (1 + H4) := by linarith [h.hu]
  have e4 : ε ≤ (1 + H4) * M := by
    have h1 : ε * (1 - A0) * (1 + H5) ≤ (1 + H4) * M * (1 - A0) := by
      have : (1 - R) * M ≤ (1 - A0) * (1 + H4) * M :=
        mul_le_mul_of_nonneg_right (by linarith only [hRx, mul_le_mul_of_nonneg_right (sub_le_sub_left h.hxA 1) (by linarith only [h.hH4] : 0 ≤ 1 + H4)]) hM0
      linarith only [this, kb]
    have h2 : ε * (1 + H5) ≤ (1 + H4) * M := le_of_mul_le_mul_right (by linarith only [h1]) hA1
    linarith only [h2, mul_nonneg he0 h.hH5]
  -- (c)
  have kc : ε * (1 - B0) ≤ y - B0 := by
    have h1 : ε * (1 - A0) ≤ (1 - R) * (Ga * (y - B0)) := by
      have : ε * (1 - A0) * (1 + H5) ≤ (1 - R) * (Ga * (y - B0)) * (1 + H5) := by
        rw [hMk] at kb; linarith only [kb]
      exact le_of_mul_le_mul_right this (by linarith [h.hH5])
    have h2 : ε * (1 - A0) * (1 - B0) ≤ (1 - R) * (1 - A0) * (y - B0) := by
      have e : (1 - R) * (Ga * (y - B0)) * (1 - B0) = (1 - R) * (1 - A0) * (y - B0) := by
        linear_combination (1 - R) * (y - B0) * h.hGa
      linarith only [e, mul_le_mul_of_nonneg_right h1 hB1.le]
    have h3 : ε * (1 - B0) ≤ (1 - R) * (y - B0) := by
      have : ε * (1 - B0) * (1 - A0) ≤ (1 - R) * (y - B0) * (1 - A0) := by linarith only [h2]
      exact le_of_mul_le_mul_right this hA1
    have t := mul_nonneg h.hR0.le (sub_nonneg.2 h.hyB)
    have e : (1 - R) * (y - B0) = (y - B0) - R * (y - B0) := by ring
    linarith
  have e3 : ε < 1 - x := by
    have h1 : ε * (1 - B0) ≤ y * (1 - B0) := by linarith only [mul_nonneg h.hB0 (by linarith : (0:ℝ) ≤ 1 - y), kc]
    have := le_of_mul_le_mul_right h1 hB1
    linarith
  refine ⟨he0, ?_, e3, e4⟩
  -- ε < 1/2
  have hWb : W * ((1 - x) * (1 - B0)) < (1 - B0) + (1 - x) := by
    have K : W * ((1 - A0) * (1 - B0)) < (1 - B0) + (1 - A0) := by
      rw [h.hW]; linarith only [mul_pos h.hR0 hB1, mul_pos h.hQ0 hA1]
    have hxa : 1 - x ≤ 1 - A0 := by linarith [h.hxA]
    have hxp : 0 < 1 - x := by linarith
    apply lt_of_mul_lt_mul_left _ hA1.le
    linarith only [mul_lt_mul_of_pos_left K hxp, mul_nonneg hB1.le (sub_nonneg.2 hxa)]
  have hη : 2 * (y - B0) < 1 - B0 := by
    by_contra hn; push Not at hn
    have hxp : 0 < 1 - x := by linarith
    have h1 : 1 ≤ ((1 - B0) / 2 - x) * W := by
      linarith only [h.hxy, mul_le_mul_of_nonneg_right hn (by linarith : (0:ℝ) ≤ W)]
    have h2 : 0 < (1 - B0) / 2 - x := by
      by_contra hc; push Not at hc
      linarith only [h1, mul_nonneg (neg_nonneg.2 hc) (by linarith only [hya, hn, hc] : (0:ℝ) ≤ W)]
    have t1 := mul_le_mul_of_nonneg_right h1 (mul_pos hxp hB1).le
    have t2 := mul_lt_mul_of_pos_left hWb h2
    linarith only [t1, t2, mul_nonneg hxp.le hx0, mul_nonneg hB1.le h.hB0, mul_nonneg hB1.le hx0]
  by_contra hn; push Not at hn
  have := mul_le_mul_of_nonneg_right hn hB1.le
  linarith

/-- identity (21)/(22): `(1-A0)(1+H4)(u+ξ) = (1-u)(Ga(1-L-Q) - (R-u))` -/
private theorem I1 (h : Sh A0 B0 x y H4 H5 Q R Ga Gb W) {L : ℝ} (hL : L * Ga = (x - A0) * (1 + H4)) :
    (1 - A0) * (1 + H4) * ((x - (1 - x) * H4) + (W - 1 - W * x)) =
      (1 - (x - (1 - x) * H4)) * (Ga * (1 - L - Q) - (R - (x - (1 - x) * H4))) := by
  have hs : (1 - A0) ≠ 0 := by linarith [h.hA1]
  have ht : (1 - B0) ≠ 0 := by linarith [h.hB1]
  have hG0 := h.Gapos.ne'
  have eGa : Ga = (1 - A0) / (1 - B0) := by field_simp; linarith [h.hGa]
  have eW : W = ((1 - R) * (1 - B0) + (1 - Q) * (1 - A0)) / ((1 - A0) * (1 - B0)) := by
    field_simp; linarith [h.hW]
  have eL : L = (x - A0) * (1 + H4) / Ga := by field_simp; linarith [hL]
  rw [eL, eW, eGa]
  field_simp
  ring

/-- The first endpoint envelope. -/
private theorem env (h : Sh A0 B0 x y H4 H5 Q R Ga Gb W) {L M ε g : ℝ} (hL : L * Ga = (x - A0) * (1 + H4))
    (hM : M * Gb = (y - B0) * (1 + H5)) (hε : ε * (1 + H5 - M) = W * x * M)
    (hg : (1 - ε) * g ≤ W - 1 - W * x) :
    (1 - M) * ((x - (1 - x) * H4) + g) < Ga * (1 + H4 - L) * (1 - L) := by
  obtain ⟨hL0, hL1⟩ := L_facts h hL
  obtain ⟨hM0, hM1⟩ := L_facts h.mirror hM
  obtain ⟨he0, he2, he3, he4⟩ := eps_facts h hM hε
  have hGa := h.Gapos
  have hA1 : 0 < 1 - A0 := by linarith [h.hA1]
  have hx1 := h.x1
  have hH4 := h.hH4
  have h1H : 0 < 1 + H4 := by linarith
  have hid := I1 h hL
  have hhu := h.hu
  obtain ⟨u, hu_def⟩ : ∃ u, u = x - (1 - x) * H4 := ⟨_, rfl⟩
  rw [← hu_def] at hid hhu ⊢
  have hc : 0 < 1 + H4 - L := by linarith [h.hQ0]
  have hL1' : 0 < 1 - L := by linarith [h.hQ0]
  have h1u : 1 - u = (1 - x) * (1 + H4) := by rw [hu_def]; ring
  have hxx : 0 < 1 - x := by linarith
  have K1 : 1 - u ≤ (1 - A0) * (1 + H4 - L) := by
    have e : (1 - A0) * L = (1 - B0) * (x - A0) * (1 + H4) := by
      have : (1 - A0) * L = Ga * (1 - B0) * L := by rw [h.hGa]
      rw [this]; linear_combination (1 - B0) * hL
    have := mul_nonneg (mul_nonneg h.hB0 (sub_nonneg.2 h.hxA)) h1H.le
    rw [h1u]; linarith only [this, e]
  have E4 : (1 + H4) * ((1 - ε) * (u + g)) < Ga * (1 + H4 - L) * (1 - L) := by
    have hxi : (1 - ε) * (u + g) ≤ (1 - ε) * u + (W - 1 - W * x) := by linarith only [hg]
    have hsub : 0 ≤ (1 - x) * (R - u) + ε * u * (1 - A0) := by
      rcases le_total 0 u with hu0 | hu0
      · have t1 := mul_nonneg hxx.le (sub_nonneg.2 hhu)
        have t2 := mul_nonneg (mul_nonneg he0 hu0) hA1.le
        linarith
      · have h5 : ε * (1 - A0) ≤ 1 - x := by linarith only [he3, mul_nonneg he0 h.hA0]
        have t1 := mul_nonneg hxx.le h.hR0.le
        have t2 := mul_le_mul_of_nonneg_right h5 (neg_nonneg.2 hu0)
        linarith only [t1, t2]
    have hpos : 0 < 1 - u := by rw [h1u]; positivity
    have hGL : 0 < Ga * (1 - L) := mul_pos hGa hL1'
    have A : (1 - u) * (Ga * (1 - L - Q)) < (1 - A0) * (1 + H4 - L) * (Ga * (1 - L)) := by
      have t1 : (1 - u) * (Ga * (1 - L - Q)) = (1 - u) * (Ga * (1 - L)) - (1 - u) * (Ga * Q) := by ring
      have t2 := mul_le_mul_of_nonneg_right K1 hGL.le
      have t3 : 0 < (1 - u) * (Ga * Q) := mul_pos hpos (mul_pos hGa h.hQ0)
      linarith
    have B : (1 - A0) * ((1 + H4) * ((1 - ε) * (u + g))) <
        (1 - A0) * (Ga * (1 + H4 - L) * (1 - L)) := by
      have t1 : (1 - A0) * ((1 + H4) * ((1 - ε) * (u + g))) ≤
          (1 - A0) * (1 + H4) * ((1 - ε) * u + (W - 1 - W * x)) := by
        have := mul_le_mul_of_nonneg_left hxi (mul_nonneg hA1.le h1H.le)
        linarith
      have e5 : (1 - A0) * (1 + H4) * ((1 - ε) * u + (W - 1 - W * x)) =
          (1 - u) * (Ga * (1 - L - Q)) - (1 - u) * (R - u) - ε * u * (1 - A0) * (1 + H4) := by
        linear_combination hid
      have e6 : (1 - u) * (R - u) + ε * u * (1 - A0) * (1 + H4) =
          (1 + H4) * ((1 - x) * (R - u) + ε * u * (1 - A0)) := by rw [h1u]; ring
      have e7 := mul_nonneg h1H.le hsub
      have e8 : (1 - A0) * (1 + H4 - L) * (Ga * (1 - L)) = (1 - A0) * (Ga * (1 + H4 - L) * (1 - L)) := by ring
      linarith
    exact lt_of_mul_lt_mul_left B hA1.le
  have E3 : 1 - M ≤ (1 + H4) * (1 - ε) := by
    have p1 : 0 ≤ H4 * ((1 + H4) - ε * (2 + H4)) := mul_nonneg hH4
      (by linarith only [hH4, mul_le_mul_of_nonneg_left he2.le (by linarith only [hH4] : (0:ℝ) ≤ 2 + H4)])
    have e9 : (1 + H4) * ((1 + H4) * (1 - ε)) - (1 + H4) * (1 - M) = H4 * ((1 + H4) - ε * (2 + H4)) + ((1 + H4) * M - ε) := by ring
    have : (1 + H4) * (1 - M) ≤ (1 + H4) * ((1 + H4) * (1 - ε)) := by linarith only [e9, p1, he4]
    exact le_of_mul_le_mul_left this h1H
  by_cases hs : 0 < u + g
  · have := mul_le_mul_of_nonneg_right E3 hs.le
    linarith only [this, E4]
  · push Not at hs
    have : (1 - M) * (u + g) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [h.hR0]) hs
    have : 0 < Ga * (1 + H4 - L) * (1 - L) := mul_pos (mul_pos hGa hc) hL1'
    linarith

/-- the scalar core: the product of the two endpoint sums is below `ce/(ad)`. -/
private theorem core (h : Sh A0 B0 x y H4 H5 Q R Ga Gb W) {L M ε ε' g g' : ℝ}
    (hL : L * Ga = (x - A0) * (1 + H4)) (hM : M * Gb = (y - B0) * (1 + H5))
    (hε : ε * (1 + H5 - M) = W * x * M) (hε' : ε' * (1 + H4 - L) = W * y * L)
    (hg : (1 - ε) * g ≤ W - 1 - W * x) (hg' : (1 - ε') * g' ≤ W - 1 - W * y)
    (hp : 0 < (x - (1 - x) * H4) + g) (hp' : 0 < (y - (1 - y) * H5) + g') :
    ((x - (1 - x) * H4) + g) * ((y - (1 - y) * H5) + g') < (1 + H4 - L) * (1 + H5 - M) := by
  obtain ⟨hL0, hL1⟩ := L_facts h hL
  obtain ⟨hM0, hM1⟩ := L_facts h.mirror hM
  have A1 := env h hL hM hε hg
  have A2 := env h.mirror hM hL hε' hg'
  have hGG := h.GaGb
  have h1 : 0 < 1 - M := by linarith [h.hR0]
  have h2 : 0 < 1 - L := by linarith [h.hQ0]
  have hc : 0 < 1 + H4 - L := by linarith [h.hQ0, h.hH4]
  have he : 0 < 1 + H5 - M := by linarith [h.hR0, h.hH5]
  have hGa := h.Gapos
  have P := mul_lt_mul'' A1 A2 (mul_pos h1 hp).le (mul_pos h2 hp').le
  have e : Ga * (1 + H4 - L) * (1 - L) * (Gb * (1 + H5 - M) * (1 - M)) =
      ((1 + H4 - L) * (1 + H5 - M)) * ((1 - M) * (1 - L)) := by
    linear_combination ((1 + H4 - L) * (1 + H5 - M) * (1 - L) * (1 - M)) * hGG
  have P2 : (((x - (1 - x) * H4) + g) * ((y - (1 - y) * H5) + g')) * ((1 - M) * (1 - L)) <
      ((1 + H4 - L) * (1 + H5 - M)) * ((1 - M) * (1 - L)) := by
    rw [← e]; linarith [P]
  exact lt_of_mul_lt_mul_right P2 (mul_pos h1 h2).le

end Minimality.LeafB.P11core

namespace Minimality.LeafB.P11aB

open Minimality.LeafB.P11core

/-! ### algebraic identities (shape variables) -/

theorem hW_alg {U V q r p w : ℝ} (hU : U < 1) (hV : V < 1) (hp : 0 < p) (hδ : 1 - p = U * q + V * r)
    (hw : p * w = q + r - 1) :
    (1 + w) * ((1 - V / (1 - U)) * (1 - U / (1 - V))) =
      (1 - (1 - r) / p) * (1 - U / (1 - V)) + (1 - (1 - q) / p) * (1 - V / (1 - U)) := by
  have h1U : (1 - U) ≠ 0 := (sub_pos.2 hU).ne'
  have h1V : (1 - V) ≠ 0 := (sub_pos.2 hV).ne'
  have hp0 := hp.ne'
  have hw' : w = (q + r - 1) / p := by field_simp; linarith
  have hp' : p = 1 - U * q - V * r := by linarith
  subst hw'
  field_simp
  subst hp'
  ring

theorem L_alg {a b c U V C : ℝ} (hα : 1 - a = U * b + V * c) (ha : 0 < a) (hC : C = b + c - (1 - a))
    (hCp : 0 < C) (hU : U < 1) :
    ((b - (1 - a)) / a) * ((1 - V) / (1 - U)) = (b / C - V / (1 - U)) * (1 + (b + c - 1) / a) := by
  have h1U : (1 - U) ≠ 0 := (sub_pos.2 hU).ne'
  have ha0 := ha.ne'
  have hC0 := hCp.ne'
  have key : (b - (1 - a)) * (1 - V) = b * (1 - U) - V * C := by
    rw [hC]; linear_combination (-1 : ℝ) * hα
  have hC1 : 1 + (b + c - 1) / a = C / a := by rw [hC]; field_simp; ring
  have e2 : (b / C - V / (1 - U)) * (C / a) = (b * (1 - U) - V * C) / ((1 - U) * a) := by
    field_simp
  rw [hC1, e2, div_mul_div_comm, key]
  ring

theorem u_alg {a b c C : ℝ} (ha : 0 < a) (hC : C = b + c - (1 - a)) (hCp : 0 < C) :
    b / C - (1 - b / C) * ((b + c - 1) / a) = (1 - c) / a := by
  have ha0 := ha.ne'
  have hC0 := hCp.ne'
  subst hC
  field_simp
  ring

private theorem h14_alg {a b c : ℝ} (ha : 0 < a) : 1 + (b + c - 1) / a - (b - (1 - a)) / a = c / a := by
  have ha0 := ha.ne'
  field_simp
  ring

/-- the (19) chain: `(1 - Wx q') gamma <= w - Wx` -/
private theorem chain19 {g Y i j k w Wx e fb q' : ℝ} (hg : 0 < g) (hY : 0 < Y) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hk : 0 ≤ k) (he : 0 < e) (hq' : e * q' = fb) (hcap : e * i ≤ fb * g)
    (h6 : g + j ≤ w * (Y + j) - Wx * (Y + j - i + k)) (hWx : 0 ≤ Wx) :
    (1 - Wx * q') * ((g + j) / (Y + j)) ≤ w - Wx := by
  have hu0 : 0 < Y + j := by linarith
  have hfb : 0 ≤ fb := by
    by_contra hn; push Not at hn
    linarith only [hcap, mul_nonneg he.le hi, mul_pos hg (neg_pos.2 hn)]
  have hq0 : 0 ≤ q' := by
    by_contra hn; push Not at hn
    linarith only [hq', hfb, mul_pos he (neg_pos.2 hn)]
  have hi' : i ≤ q' * g := by
    have : e * i ≤ e * (q' * g) := by nlinarith only [hg, hq', hcap]
    exact le_of_mul_le_mul_left this he
  have hi'' : i ≤ q' * (g + j) := by linarith only [hi', mul_nonneg hq0 hj]
  have hγ : (g + j) / (Y + j) * (Y + j) = g + j := div_mul_cancel₀ _ hu0.ne'
  have key : (1 - Wx * q') * (g + j) ≤ (w - Wx) * (Y + j) := by
    linarith only [h6, mul_le_mul_of_nonneg_left hi'' hWx, mul_nonneg hWx hk]
  have : ((1 - Wx * q') * ((g + j) / (Y + j))) * (Y + j) ≤ (w - Wx) * (Y + j) := by
    rw [mul_assoc, hγ]; exact key
  exact le_of_mul_le_mul_right this hu0

private theorem div6 {C b g j Y i k w : ℝ} (hC : 0 < C)
    (h6 : C * (g + j) ≤ C * w * (Y + j) - (1 + w) * b * (Y + j - i + k)) :
    g + j ≤ w * (Y + j) - ((1 + w) * (b / C)) * (Y + j - i + k) := by
  have hC0 := hC.ne'
  have e2 : C * (((1 + w) * (b / C)) * (Y + j - i + k)) = (1 + w) * b * (Y + j - i + k) := by
    field_simp
  have : C * (g + j) ≤ C * (w * (Y + j) - ((1 + w) * (b / C)) * (Y + j - i + k)) := by
    linarith only [h6, e2]
  exact le_of_mul_le_mul_left this hC

theorem gam_lt {g Y i j k w C b : ℝ} (hC : 0 < C) (hb : 0 < b) (hw1 : 0 < 1 + w) (hi : i < Y + j)
    (hk : 0 ≤ k) (h6 : C * (g + j) ≤ C * w * (Y + j) - (1 + w) * b * (Y + j - i + k)) :
    g + j < w * (Y + j) := by
  by_contra hn; push Not at hn
  linarith only [h6, mul_le_mul_of_nonneg_left hn hC.le, mul_pos (mul_pos hw1 hb) (by linarith : 0 < Y + j - i + k)]

theorem cap_i {g Y i j k e f β : ℝ} (hg : 0 < g) (hY : 0 < Y) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hgY : j ^ 2 < g * Y) (he : 0 < e)
    (hcap : e * ((Y + j) * i + (g + j) * k) ≤ (f - β) * (g * Y - j ^ 2)) : e * i ≤ (f - β) * g := by
  have hu0 : 0 < Y + j := by linarith
  have hfb : 0 ≤ f - β := by
    by_contra hn; push Not at hn
    linarith only [hcap, mul_pos (neg_pos.2 hn) (sub_pos.2 hgY), mul_nonneg he.le (mul_nonneg hu0.le hi),
      mul_nonneg he.le (mul_nonneg (by linarith : (0:ℝ) ≤ g + j) hk)]
  have h1 : e * ((Y + j) * i) ≤ (f - β) * (g * (Y + j)) := by
    nlinarith only [hcap, hfb, mul_nonneg he.le (mul_nonneg (by linarith : (0:ℝ) ≤ g + j) hk), mul_nonneg hfb (mul_nonneg hg.le hj)]
  have : (Y + j) * (e * i) ≤ (Y + j) * ((f - β) * g) := by linarith only [h1]
  exact le_of_mul_le_mul_left this hu0

/-! ### the raw scalar context -/

structure Raw (g X Y i j k a b c d e f p q r U V w m h : ℝ) : Prop where
  hg : 0 < g
  hX : 0 < X
  hY : 0 < Y
  hi : 0 ≤ i
  hj : 0 ≤ j
  hk : 0 ≤ k
  hgX : i ^ 2 < g * X
  hgY : j ^ 2 < g * Y
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  he : 0 < e
  hf : 0 < f
  hp : 0 < p
  hq1 : q ≤ 1
  hr1 : r ≤ 1
  hpq : 1 < p + q
  hpr : 1 < p + r
  hp1 : p < 1
  hU0 : 0 ≤ U
  hV0 : 0 ≤ V
  hU1 : U < 1
  hV1 : V < 1
  hα : 1 - a = U * b + V * c
  hβ : 1 - d = U * e + V * f
  hδ : 1 - p = U * q + V * r
  hw : p * w = q + r - 1
  hcap4 : c * ((X + i) * j + (g + i) * k) ≤ (b - (1 - a)) * (g * X - i ^ 2)
  hcap5 : e * ((Y + j) * i + (g + j) * k) ≤ (f - (1 - d)) * (g * Y - j ^ 2)
  hji : j < X + i
  hij : i < Y + j
  h3a : 1 ≤ b + c
  h3b : 1 ≤ e + f
  hm : 0 < m
  hh : 0 < h
  hmh : m + h = p * w
  hnb : p * (1 + w) * b ≤ m * (b + c - (1 - a))
  hnf : p * (1 + w) * f ≤ h * (e + f - (1 - d))
  h5a : b + c - (1 - a) < a * (1 + w)
  h5b : e + f - (1 - d) < d * (1 + w)
  h6a : (b + c - (1 - a)) * (g + j) ≤ (b + c - (1 - a)) * w * (Y + j) - (1 + w) * b * (Y + j - i + k)
  h6b : (e + f - (1 - d)) * (g + i) ≤ (e + f - (1 - d)) * w * (X + i) - (1 + w) * f * (X + i - j + k)
  h7a : p * (1 - c) ≤ a * (1 - r)
  h7b : p * (1 - e) ≤ d * (1 - q)
  hΔ : 0 < c * e - b * f
  hkV : V * i ≤ k
  hkU : U * j ≤ k

section
variable {g X Y i j k a b c d e f p q r U V w m h : ℝ}

private theorem Raw.UVpos (R : Raw g X Y i j k a b c d e f p q r U V w m h) : 0 < U ∨ 0 < V := by
  by_contra hn; push Not at hn
  have hU : U = 0 := le_antisymm hn.1 R.hU0
  have hV : V = 0 := le_antisymm hn.2 R.hV0
  have := R.hδ; rw [hU, hV] at this; linarith [R.hp1]

theorem Raw.al_pos (R : Raw g X Y i j k a b c d e f p q r U V w m h) : 0 < 1 - a := by
  rcases R.UVpos with hU | hV
  · linarith only [R.hα, mul_pos hU R.hb, mul_nonneg R.hV0 R.hc.le]
  · nlinarith [R.hα, mul_pos hV R.hc, mul_nonneg R.hU0 R.hb.le]

theorem Raw.be_pos (R : Raw g X Y i j k a b c d e f p q r U V w m h) : 0 < 1 - d := by
  rcases R.UVpos with hU | hV
  · nlinarith [R.hβ, mul_pos hU R.he, mul_nonneg R.hV0 R.hf.le]
  · nlinarith [R.hβ, mul_pos hV R.hf, mul_nonneg R.hU0 R.he.le]

private theorem Raw.bal (R : Raw g X Y i j k a b c d e f p q r U V w m h) : 1 - a ≤ b := by
  by_contra hn; push Not at hn
  have hX2 : 0 < g * X - i ^ 2 := by linarith [R.hgX]
  have hA4 : 0 ≤ c * ((X + i) * j + (g + i) * k) :=
    mul_nonneg R.hc.le (add_nonneg (mul_nonneg (add_nonneg R.hX.le R.hi) R.hj)
      (mul_nonneg (add_nonneg R.hg.le R.hi) R.hk))
  linarith only [hA4, mul_pos (sub_pos.2 hn) hX2, R.hcap4]

theorem Raw.fbe (R : Raw g X Y i j k a b c d e f p q r U V w m h) : 1 - d ≤ f := by
  by_contra hn; push Not at hn
  have hY2 : 0 < g * Y - j ^ 2 := by linarith [R.hgY]
  have hA4 : 0 ≤ e * ((Y + j) * i + (g + j) * k) :=
    mul_nonneg R.he.le (add_nonneg (mul_nonneg (add_nonneg R.hY.le R.hj) R.hi)
      (mul_nonneg (add_nonneg R.hg.le R.hj) R.hk))
  linarith only [hA4, mul_pos (sub_pos.2 hn) hY2, R.hcap5]

theorem Raw.cal (R : Raw g X Y i j k a b c d e f p q r U V w m h) : 1 - a < c := by
  by_contra hn; push Not at hn
  have e1 : p * (1 + w) * b = (p + m + h) * b := by
    rw [show p * (1 + w) = p + p * w by ring, ← R.hmh]; ring
  linarith only [e1, mul_nonneg R.hm.le (sub_nonneg.2 hn), mul_pos (add_pos R.hp R.hh) R.hb, R.hnb]

theorem Raw.ebe (R : Raw g X Y i j k a b c d e f p q r U V w m h) : 1 - d < e := by
  by_contra hn; push Not at hn
  have e1 : p * (1 + w) * f = (p + m + h) * f := by
    rw [show p * (1 + w) = p + p * w by ring, ← R.hmh]; ring
  nlinarith [mul_nonneg R.hh.le (sub_nonneg.2 hn), mul_pos (add_pos R.hp R.hm) R.hf, R.hnf]

theorem Raw.d0 (R : Raw g X Y i j k a b c d e f p q r U V w m h) : U + V < 1 := by
  have hal := R.al_pos
  have hb := R.bal
  have hc := R.cal
  by_contra hn; push Not at hn
  have h1 : 1 - a ≥ (U + V) * (1 - a) + V * (c - (1 - a)) := by
    linarith only [mul_nonneg R.hU0 (sub_nonneg.2 hb), R.hα]
  have h2 : (U + V) * (1 - a) ≥ 1 - a := by nlinarith
  have h3 : V * (c - (1 - a)) ≤ 0 := by linarith
  have hV : V = 0 := by
    by_contra hV0
    have : 0 < V := lt_of_le_of_ne R.hV0 (Ne.symm hV0)
    linarith only [h1, h2, mul_pos this (sub_pos.2 hc)]
  rw [hV] at hn; linarith [R.hU1]

theorem Raw.hw1 (R : Raw g X Y i j k a b c d e f p q r U V w m h) : 0 < w := by
  have : 0 < p * w := by rw [← R.hmh]; exact add_pos R.hm R.hh
  exact (pos_iff_pos_of_mul_pos this).1 R.hp

end

/-! ### the final contradiction -/

set_option maxHeartbeats 4000000 in
theorem double_false {g X Y i j k a b c d e f p q r U V w m h E D F E' D' F' : ℝ}
    (R : Raw g X Y i j k a b c d e f p q r U V w m h)
    (hE : E = e * X + (1 - d) * i - f * k) (hD : D = f * Y + (1 - d) * j - e * k)
    (hF : F = (1 - d) * g + e * i + f * j)
    (hE' : E' = c * Y + (1 - a) * j - b * k) (hD' : D' = b * X + (1 - a) * i - c * k)
    (hF' : F' = (1 - a) * g + b * i + c * j)
    (hP4 : q * D' - (1 - r) * E' - p * F' ≤ 0) (hP5 : r * D - (1 - q) * E - p * F ≤ 0)
    (hD4 : b * E + (c - 1) * D - a * F ≤ 0) (hD5 : f * E' + (e - 1) * D' - d * F' ≤ 0) : False := by
  have hal := R.al_pos
  have hbe := R.be_pos
  have hbal := R.bal
  have hfbe := R.fbe
  have hcal := R.cal
  have hebe := R.ebe
  have hd0 := R.d0
  have hw0 := R.hw1
  have hw1 : 0 < 1 + w := by linarith
  have hC4 : 0 < b + c - (1 - a) := by linarith
  have hC5 : 0 < e + f - (1 - d) := by linarith
  have hDpos : 0 < D := by
    rw [hD]
    exact LeafB.wall_Dpos_scalar R.hg R.hY R.hi R.hj R.he R.hf hbe R.hcap5
  have hD'pos : 0 < D' := by
    rw [hD']
    have := LeafB.wall_Dpos_scalar (g := g) (Y := X) (i := j) (j := i) (k := k) (e := c) (f := b)
      (β := 1 - a) R.hg R.hX R.hj R.hi R.hc R.hb hal R.hcap4
    exact this
  obtain ⟨-, hFD⟩ := B2.cap_pair (g := g) (Y := Y) (i := i) (j := j) (k := k) (e := e) (f := f)
    (β := 1 - d) R.hg R.hY R.hgY R.hi R.hj R.hk R.he R.hcap5
  obtain ⟨-, hFD'⟩ := B2.cap_pair (g := g) (Y := X) (i := j) (j := i) (k := k) (e := c) (f := b)
    (β := 1 - a) R.hg R.hX R.hgX R.hj R.hi R.hk R.hc R.hcap4
  have hFD1 : (Y + j) * F ≤ (g + j) * D := by rw [hF, hD]; linarith only [hFD]
  have hFD2 : (X + i) * F' ≤ (g + i) * D' := by rw [hF', hD']; linarith only [hFD']
  have hgl : g + j < w * (Y + j) := gam_lt hC4 R.hb hw1 R.hij R.hk R.h6a
  have hgl' : g + i < w * (X + i) := gam_lt hC5 R.hf hw1 R.hji R.hk R.h6b
  have hFlt : F < w * D := by
    have : (Y + j) * F < (Y + j) * (w * D) := by
      linarith only [hFD1, mul_lt_mul_of_pos_right hgl hDpos]
    exact lt_of_mul_lt_mul_left this (by linarith [R.hY, R.hj])
  have hFlt' : F' < w * D' := by
    have : (X + i) * F' < (X + i) * (w * D') := by
      linarith only [hFD2, mul_lt_mul_of_pos_right hgl' hD'pos]
    exact lt_of_mul_lt_mul_left this (by linarith [R.hX, R.hi])
  have hq : q < 1 := by
    refine lt_of_le_of_ne R.hq1 (fun hq => ?_)
    have h1 := mul_lt_mul_of_pos_left hFlt R.hp
    have h2 : p * (w * D) = r * D := by
      calc p * (w * D) = (p * w) * D := by ring
        _ = (q + r - 1) * D := by rw [R.hw]
        _ = r * D := by rw [hq]; ring
    have h3 : (1 - q) * E = 0 := by rw [hq]; ring
    linarith only [h1, h2, h3, hP5]
  have hr : r < 1 := by
    refine lt_of_le_of_ne R.hr1 (fun hr => ?_)
    have h1 := mul_lt_mul_of_pos_left hFlt' R.hp
    have h2 : p * (w * D') = q * D' := by
      calc p * (w * D') = (p * w) * D' := by ring
        _ = (q + r - 1) * D' := by rw [R.hw]
        _ = q * D' := by rw [hr]; ring
    have h3 : (1 - r) * E' = 0 := by rw [hr]; ring
    linarith only [h1, h2, h3, hP4]
  -- Sh instance
  have h1U : (1 - U) ≠ 0 := (sub_pos.2 R.hU1).ne'
  have h1V : (1 - V) ≠ 0 := (sub_pos.2 R.hV1).ne'
  have ha0 := R.ha.ne'
  have hd0' := R.hd.ne'
  have hC40 := hC4.ne'
  have hC50 := hC5.ne'
  have hp0 := R.hp.ne'
  have hU1' : 0 < 1 - U := sub_pos.2 R.hU1
  have hV1' : 0 < 1 - V := sub_pos.2 R.hV1
  have hn : 0 < p * (1 + w) := mul_pos R.hp hw1
  have hxy : (b / (b + c - (1 - a)) + f / (e + f - (1 - d))) * (1 + w) ≤ (1 + w) - 1 := by
    have t1 : b / (b + c - (1 - a)) ≤ m / (p * (1 + w)) :=
      (div_le_div_iff₀ hC4 hn).2 (by linarith only [R.hnb])
    have t2 : f / (e + f - (1 - d)) ≤ h / (p * (1 + w)) :=
      (div_le_div_iff₀ hC5 hn).2 (by linarith only [R.hnf])
    have t3 : m / (p * (1 + w)) + h / (p * (1 + w)) = w / (1 + w) := by
      rw [← add_div, R.hmh]; field_simp
    have t4 : b / (b + c - (1 - a)) + f / (e + f - (1 - d)) ≤ w / (1 + w) := by linarith
    have := (le_div_iff₀ hw1).1 t4
    linarith
  have hSh : Sh (V / (1 - U)) (U / (1 - V)) (b / (b + c - (1 - a))) (f / (e + f - (1 - d)))
      ((b + c - 1) / a) ((e + f - 1) / d) ((1 - q) / p) ((1 - r) / p) ((1 - V) / (1 - U))
      ((1 - U) / (1 - V)) (1 + w) := by
    refine ⟨div_nonneg R.hV0 hU1'.le, (div_lt_one hU1').2 (by linarith),
      div_nonneg R.hU0 hV1'.le, (div_lt_one hV1').2 (by linarith),
      div_pos (sub_pos.2 hq) R.hp, (div_lt_one R.hp).2 (by linarith [R.hpq]),
      div_pos (sub_pos.2 hr) R.hp, (div_lt_one R.hp).2 (by linarith [R.hpr]),
      by field_simp; ring, by field_simp; ring,
      hW_alg R.hU1 R.hV1 R.hp R.hδ R.hw,
      div_nonneg (by linarith [R.h3a]) R.ha.le,
      (div_lt_iff₀ R.ha).2 (by linarith only [R.h5a]),
      div_nonneg (by linarith [R.h3b]) R.hd.le,
      (div_lt_iff₀ R.hd).2 (by linarith only [R.h5b]),
      ?_, ?_, ?_, ?_, hxy⟩
    · rw [u_alg (C := b + c - (1 - a)) R.ha rfl hC4, div_le_div_iff₀ R.ha R.hp]; linarith only [R.h7a]
    · have := u_alg R.hd (b := f) (c := e) (C := e + f - (1 - d)) (by ring) hC5
      rw [show f + e - 1 = e + f - 1 by ring] at this
      rw [this, div_le_div_iff₀ R.hd R.hp]; linarith only [R.h7b]
    · rw [div_le_div_iff₀ hU1' hC4]
      linarith only [mul_nonneg hV1'.le (sub_nonneg.2 hbal), R.hα]
    · rw [div_le_div_iff₀ hV1' hC5]
      linarith only [mul_nonneg hU1'.le (sub_nonneg.2 hfbe), R.hβ]
  have hu_eq : b / (b + c - (1 - a)) - (1 - b / (b + c - (1 - a))) * ((b + c - 1) / a) = (1 - c) / a :=
    u_alg (C := b + c - (1 - a)) R.ha rfl hC4
  have hv_eq : f / (e + f - (1 - d)) - (1 - f / (e + f - (1 - d))) * ((e + f - 1) / d) = (1 - e) / d := by
    have := u_alg R.hd (b := f) (c := e) (C := e + f - (1 - d)) (by ring) hC5
    rw [show f + e - 1 = e + f - 1 by ring] at this
    exact this
  have hL : ((b - (1 - a)) / a) * ((1 - V) / (1 - U)) =
      (b / (b + c - (1 - a)) - V / (1 - U)) * (1 + (b + c - 1) / a) := by
    exact L_alg (C := b + c - (1 - a)) R.hα R.ha rfl hC4 R.hU1
  have hM : ((f - (1 - d)) / d) * ((1 - U) / (1 - V)) =
      (f / (e + f - (1 - d)) - U / (1 - V)) * (1 + (e + f - 1) / d) := by
    have := L_alg (a := d) (b := f) (c := e) (U := V) (V := U) (C := e + f - (1 - d))
      (by linarith only [R.hβ]) R.hd (by ring) hC5 R.hV1
    rw [show f + e - 1 = e + f - 1 by ring] at this; exact this
  -- the endpoint errors and the (19) chain
  have h15 : 1 + (e + f - 1) / d - (f - (1 - d)) / d = e / d := by
    have := h14_alg (a := d) (b := f) (c := e) R.hd
    rwa [show f + e - 1 = e + f - 1 by ring] at this
  have h14 := h14_alg (a := a) (b := b) (c := c) R.ha
  have he0 := R.he.ne'
  have hc0 := R.hc.ne'
  have hq' : e * ((f - (1 - d)) / e) = f - (1 - d) := by field_simp
  have hq'' : c * ((b - (1 - a)) / c) = b - (1 - a) := by field_simp
  have hWx : 0 ≤ (1 + w) * (b / (b + c - (1 - a))) := mul_nonneg hw1.le (div_nonneg R.hb.le hC4.le)
  have hWy : 0 ≤ (1 + w) * (f / (e + f - (1 - d))) := mul_nonneg hw1.le (div_nonneg R.hf.le hC5.le)
  have hε : ((1 + w) * (b / (b + c - (1 - a))) * ((f - (1 - d)) / e)) * (1 + (e + f - 1) / d - (f - (1 - d)) / d)
      = (1 + w) * (b / (b + c - (1 - a))) * ((f - (1 - d)) / d) := by
    rw [h15]; field_simp
  have hε' : ((1 + w) * (f / (e + f - (1 - d))) * ((b - (1 - a)) / c)) * (1 + (b + c - 1) / a - (b - (1 - a)) / a)
      = (1 + w) * (f / (e + f - (1 - d))) * ((b - (1 - a)) / a) := by
    rw [h14]; field_simp
  have hYj : 0 < Y + j := by linarith only [R.hY, R.hj]
  have hXi : 0 < X + i := by linarith only [R.hX, R.hi]
  have hg1 : (1 - (1 + w) * (b / (b + c - (1 - a))) * ((f - (1 - d)) / e)) * ((g + j) / (Y + j)) ≤
      (1 + w) - 1 - (1 + w) * (b / (b + c - (1 - a))) := by
    have := chain19 R.hg R.hY R.hi R.hj R.hk R.he hq'
      (cap_i R.hg R.hY R.hi R.hj R.hk R.hgY R.he R.hcap5) (div6 hC4 R.h6a) hWx
    linarith only [this]
  have hg2 : (1 - (1 + w) * (f / (e + f - (1 - d))) * ((b - (1 - a)) / c)) * ((g + i) / (X + i)) ≤
      (1 + w) - 1 - (1 + w) * (f / (e + f - (1 - d))) := by
    have := chain19 (g := g) (Y := X) (i := j) (j := i) (k := k) R.hg R.hX R.hj R.hi R.hk R.hc hq''
      (cap_i (g := g) (Y := X) (i := j) (j := i) (k := k) (e := c) (f := b) (β := 1 - a) R.hg R.hX R.hj R.hi R.hk
        R.hgX R.hc R.hcap4) (div6 hC5 R.h6b) hWy
    linarith only [this]
  -- positivity of the endpoint sums
  have key1 : b * E - e * D' = (c * e - b * f) * (k - V * i) := by
    rw [hE, hD']; linear_combination (i * b) * R.hβ - (i * e) * R.hα
  have key2 : f * E' - c * D = (c * e - b * f) * (k - U * j) := by
    rw [hE', hD]; linear_combination (j * f) * R.hα - (j * c) * R.hβ
  have k1 : e * D' ≤ b * E := by linarith only [key1, mul_nonneg R.hΔ.le (sub_nonneg.2 R.hkV)]
  have k2 : c * D ≤ f * E' := by linarith only [key2, mul_nonneg R.hΔ.le (sub_nonneg.2 R.hkU)]
  have hbE0 : 0 < b * E := lt_of_lt_of_le (mul_pos R.he hD'pos) k1
  have hfE0 : 0 < f * E' := lt_of_lt_of_le (mul_pos R.hc hDpos) k2
  have hFg : F ≤ (g + j) / (Y + j) * D := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hYj]; linarith only [hFD1]
  have hFg' : F' ≤ (g + i) / (X + i) * D' := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hXi]; linarith only [hFD2]
  have hbE : b * E ≤ a * ((1 - c) / a + (g + j) / (Y + j)) * D := by
    have e1 : a * ((1 - c) / a + (g + j) / (Y + j)) * D = (1 - c) * D + a * ((g + j) / (Y + j) * D) := by
      field_simp
    rw [e1]; linarith only [hD4, mul_le_mul_of_nonneg_left hFg R.ha.le]
  have hbE' : f * E' ≤ d * ((1 - e) / d + (g + i) / (X + i)) * D' := by
    have e1 : d * ((1 - e) / d + (g + i) / (X + i)) * D' = (1 - e) * D' + d * ((g + i) / (X + i) * D') := by
      field_simp
    rw [e1]; linarith only [hD5, mul_le_mul_of_nonneg_left hFg' R.hd.le]
  have hT : 0 < (1 - c) / a + (g + j) / (Y + j) := by
    by_contra hn; push Not at hn
    have : a * ((1 - c) / a + (g + j) / (Y + j)) * D ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos R.ha.le hn) hDpos.le
    linarith only [this, hbE, hbE0]
  have hT' : 0 < (1 - e) / d + (g + i) / (X + i) := by
    by_contra hn; push Not at hn
    have : d * ((1 - e) / d + (g + i) / (X + i)) * D' ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos R.hd.le hn) hD'pos.le
    linarith only [this, hbE', hfE0]
  have hcore := P11core.core hSh hL hM hε hε' hg1 hg2 (by rw [hu_eq]; exact hT) (by rw [hv_eq]; exact hT')
  rw [hu_eq, hv_eq, h14, h15] at hcore
  have hA : a * d * (((1 - c) / a + (g + j) / (Y + j)) * ((1 - e) / d + (g + i) / (X + i))) < c * e := by
    have h1 := mul_lt_mul_of_pos_left hcore (mul_pos R.ha R.hd)
    have h2 : a * d * (c / a * (e / d)) = c * e := by field_simp
    linarith only [h1, h2]
  have P1 : (e * D') * (c * D) ≤ (b * E) * (f * E') := mul_le_mul k1 k2 (mul_nonneg R.hc.le hDpos.le) hbE0.le
  have P2 : (b * E) * (f * E') ≤ (a * ((1 - c) / a + (g + j) / (Y + j)) * D) *
      (d * ((1 - e) / d + (g + i) / (X + i)) * D') :=
    mul_le_mul hbE hbE' hfE0.le (mul_nonneg (mul_nonneg R.ha.le hT.le) hDpos.le)
  have P3 : (a * d * (((1 - c) / a + (g + j) / (Y + j)) * ((1 - e) / d + (g + i) / (X + i)))) * (D * D') <
      (c * e) * (D * D') := mul_lt_mul_of_pos_right hA (mul_pos hDpos hD'pos)
  linarith only [P1, P2, P3]


end Minimality.LeafB.P11aB

namespace Minimality.LeafB.P11aB

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
  Minimality.C2E36 Minimality.A66

variable {x : Fin 7 → ℝ³}

/-- foot row `n f <= h C5` with `n = p (1 + w)`, `C5 = e + f - (1 - d)`. -/
theorem br_nf (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) (hq1 : Yf x 3 1 ≤ 1) (hr1 : Yf x 3 2 ≤ 1)
    (hR : U36g.Residue236 F) :
    oblX0 x 3 * (1 + omega3 x) * oblX6 x 5 ≤
      WallEdges.hh x * (oblX2 x 5 + oblX6 x 5 - (1 - oblX0 x 5)) := by
  have hpw := omega3_mul_X0 F
  have Tt := M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hW := (A84.W_signs F hCR hq1 hr1 hR).2.2.1
  rw [A84.Wv_eq, WallEdges.Wv_rep F] at hW
  set κ := - F.f 2 (x 1) with hκ
  have hκp : 0 < κ := by have := F.neg 2 1 (by decide); rw [hκ]; linarith
  have n0 : ⟪F.N 2, x 0 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 2 0 (by decide)]; ring
  have n2 : ⟪F.N 2, x 2 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 2 2 (by decide)]; ring
  have n5 : ⟪F.N 2, x 5 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 2 5 (by decide)]; ring
  set c6 := ⟪F.N 2, x 6 - x 1⟫ with hc6
  have E2 := congrArg (fun v : ℝ³ => ⟪F.N 2, v⟫) (coord_eq F 5)
  simp only [inner_add_right, real_inner_smul_right] at E2
  rw [n5, n0, n2, ← hc6] at E2
  simp only [inner_add_right, real_inner_smul_right] at hW
  rw [n0, n2, ← hc6] at hW
  have key : κ * (oblX0 x 3 * (1 + omega3 x) * oblX6 x 5 -
      WallEdges.hh x * (oblX2 x 5 + oblX6 x 5 - (1 - oblX0 x 5))) =
      oblX6 x 5 * (oblX0 x 3 * κ + WallEdges.mm x * κ + WallEdges.hh x * c6) := by
    have hm := Rows.m_add_h (x := x)
    linear_combination (WallEdges.hh x) * E2 + (κ * oblX6 x 5) * hpw - (κ * oblX6 x 5) * hm
  have : κ * (oblX0 x 3 * (1 + omega3 x) * oblX6 x 5 -
      WallEdges.hh x * (oblX2 x 5 + oblX6 x 5 - (1 - oblX0 x 5))) ≤ 0 := by
    rw [key]; exact mul_nonpos_of_nonneg_of_nonpos hf.le hW
  have := nonpos_of_mul_nonpos_right this hκp
  linarith [this]

/-- foot row `n b <= m C4` with `C4 = b + c - (1 - a)`. -/

theorem br_nb (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) (hq1 : Yf x 3 1 ≤ 1) (hr1 : Yf x 3 2 ≤ 1)
    (hR : U36g.Residue236 F) :
    oblX0 x 3 * (1 + omega3 x) * oblX2 x 4 ≤
      WallEdges.mm x * (oblX2 x 4 + oblX6 x 4 - (1 - oblX0 x 4)) := by
  have hpw := omega3_mul_X0 F
  have Tt := M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have hW := (A84.W_signs F hCR hq1 hr1 hR).2.2.2.2.1
  rw [A84.Wv_eq, WallEdges.Wv_rep F] at hW
  set κ := - F.f 4 (x 1) with hκ
  have hκp : 0 < κ := by have := F.neg 4 1 (by decide); rw [hκ]; linarith
  have n0 : ⟪F.N 4, x 0 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 4 0 (by decide)]; ring
  have n6 : ⟪F.N 4, x 6 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 4 6 (by decide)]; ring
  have n4 : ⟪F.N 4, x 4 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 4 4 (by decide)]; ring
  set c2 := ⟪F.N 4, x 2 - x 1⟫ with hc2
  have E2 := congrArg (fun v : ℝ³ => ⟪F.N 4, v⟫) (coord_eq F 4)
  simp only [inner_add_right, real_inner_smul_right] at E2
  rw [n4, n0, n6, ← hc2] at E2
  simp only [inner_add_right, real_inner_smul_right] at hW
  rw [n0, n6, ← hc2] at hW
  have key : κ * (oblX0 x 3 * (1 + omega3 x) * oblX2 x 4 -
      WallEdges.mm x * (oblX2 x 4 + oblX6 x 4 - (1 - oblX0 x 4))) =
      oblX2 x 4 * (oblX0 x 3 * κ + WallEdges.hh x * κ + WallEdges.mm x * c2) := by
    have hm := Rows.m_add_h (x := x)
    linear_combination (WallEdges.mm x) * E2 + (κ * oblX2 x 4) * hpw - (κ * oblX2 x 4) * hm
  have : κ * (oblX0 x 3 * (1 + omega3 x) * oblX2 x 4 -
      WallEdges.mm x * (oblX2 x 4 + oblX6 x 4 - (1 - oblX0 x 4))) ≤ 0 := by
    rw [key]; exact mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith)
  have := nonpos_of_mul_nonpos_right this hκp
  linarith [this]



theorem q_lt4 (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 4 + oblX6 x 4 < 1 + oblX0 x 4 * omega3 x := by
  have Tt := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := p3_pos F
  have hpw := omega3_mul_X0 F
  have hk : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have h4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have c4 : ⟪F.N 7, x 4 - x 1⟫ = F.f 7 (x 4) - F.f 7 (x 1) := F.inner_sub _ _ _
  have c3 : ⟪F.N 7, x 3 - x 1⟫ = - F.f 7 (x 1) := by rw [F.inner_sub, F.zero 7 3 (by decide)]; ring
  have c2 : ⟪F.N 7, x 2 - x 1⟫ = - F.f 7 (x 1) := by rw [F.inner_sub, F.zero 7 2 (by decide)]; ring
  have c6 : ⟪F.N 7, x 6 - x 1⟫ = - F.f 7 (x 1) := by rw [F.inner_sub, F.zero 7 6 (by decide)]; ring
  have e3 := coord_eq F 3
  have e4 := coord_eq F 4
  have c0 := congrArg (fun v : ℝ³ => ⟪F.N 7, v⟫) e3
  have c4' := congrArg (fun v : ℝ³ => ⟪F.N 7, v⟫) e4
  simp only [inner_add_right, real_inner_smul_right] at c0 c4'
  rw [c3, c2, c6] at c0
  rw [c4, c2, c6] at c4'
  set a0 := ⟪F.N 7, x 0 - x 1⟫
  set κ := - F.f 7 (x 1) with hκ
  have hκp : 0 < κ := by rw [hκ]; linarith
  -- p a0 + (q + r) κ = κ ; a0 = -w κ
  have ha0 : a0 = - omega3 x * κ := by
    have : oblX0 x 3 * (a0 + omega3 x * κ) = 0 := by
      nlinarith only [hpw, hk, c0]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have : (F.f 7 (x 4) - F.f 7 (x 1)) = oblX0 x 4 * a0 + oblX2 x 4 * κ + oblX6 x 4 * κ := by linarith
  have : F.f 7 (x 4) = κ * (-(oblX0 x 4) * omega3 x + oblX2 x 4 + oblX6 x 4 - 1) := by
    rw [ha0] at this; rw [hκ] at this ⊢; linarith
  have h4' : κ * (-(oblX0 x 4) * omega3 x + oblX2 x 4 + oblX6 x 4 - 1) < 0 := by rw [← this]; exact h4
  have : -(oblX0 x 4) * omega3 x + oblX2 x 4 + oblX6 x 4 - 1 < 0 := by
    by_contra h; push Not at h; linarith only [h4, this, mul_nonneg hκp.le h]
  linarith

theorem br_delta (F : S0xFac 9 s0x_S24 x) :
    oblX6 x 5 * (oblX2 x 4 - (1 - oblX0 x 4)) < oblX6 x 4 * (oblX2 x 5 - (1 - oblX0 x 5)) := by
  have Tt := M4.type24OfFac F
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  set κ := - F.f 2 (x 1) with hκ
  have hκp : 0 < κ := by have := F.neg 2 1 (by decide); rw [hκ]; linarith
  have n0 : ⟪F.N 2, x 0 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 2 0 (by decide)]; ring
  have n2 : ⟪F.N 2, x 2 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 2 2 (by decide)]; ring
  have n5 : ⟪F.N 2, x 5 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 2 5 (by decide)]; ring
  have n4 : ⟪F.N 2, x 4 - x 1⟫ < κ := by
    rw [F.inner_sub]; linarith [F.neg 2 4 (by decide)]
  set c6 := ⟪F.N 2, x 6 - x 1⟫ with hc6
  have E5 := congrArg (fun v : ℝ³ => ⟪F.N 2, v⟫) (coord_eq F 5)
  simp only [inner_add_right, real_inner_smul_right] at E5
  rw [n5, n0, n2, ← hc6] at E5
  have E4 := congrArg (fun v : ℝ³ => ⟪F.N 2, v⟫) (coord_eq F 4)
  simp only [inner_add_right, real_inner_smul_right] at E4
  rw [n0, n2, ← hc6] at E4
  rw [E4] at n4
  have key : κ * (oblX6 x 5 * (oblX2 x 4 - (1 - oblX0 x 4)) - oblX6 x 4 * (oblX2 x 5 - (1 - oblX0 x 5))) =
      oblX6 x 5 * (oblX0 x 4 * κ + oblX2 x 4 * κ + oblX6 x 4 * c6 - κ) := by
    linear_combination (oblX6 x 4) * E5
  have : κ * (oblX6 x 5 * (oblX2 x 4 - (1 - oblX0 x 4)) - oblX6 x 4 * (oblX2 x 5 - (1 - oblX0 x 5))) < 0 := by
    rw [key]; exact mul_neg_of_pos_of_neg hf (by linarith)
  have := (mul_neg_iff.1 this).resolve_right (fun h' => absurd h'.1 (not_lt.2 hκp.le))
  linarith [this.2]

theorem br_p4 (F : S0xFac 9 s0x_S24 x) (h4 : Res236K.P4 x ≤ 0) :
    -oblX0 x 3 * (-⟪x 0 - x 1, x 4 - x 0⟫) + oblX2 x 3 * ⟪x 2 - x 1, x 4 - x 0⟫ +
      (oblX6 x 3 - 1) * ⟪x 6 - x 1, x 4 - x 0⟫ ≤ 0 := by
  have e : ⟪x 4 - x 0, x 3 - x 6⟫ = -oblX0 x 3 * (-⟪x 0 - x 1, x 4 - x 0⟫) +
      oblX2 x 3 * ⟪x 2 - x 1, x 4 - x 0⟫ + (oblX6 x 3 - 1) * ⟪x 6 - x 1, x 4 - x 0⟫ := by
    rw [show x 3 - x 6 = B2.b2vec x (oblX0 x 3) (oblX2 x 3) (oblX6 x 3 - 1) by
      unfold B2.b2vec; rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, A66.coord_eq F 3]; module]
    unfold B2.b2vec
    simp only [inner_add_right, real_inner_smul_right]
    rw [real_inner_comm (x 4 - x 0) (x 0 - x 1), real_inner_comm (x 4 - x 0) (x 2 - x 1),
      real_inner_comm (x 4 - x 0) (x 6 - x 1)]
    ring
  unfold Res236K.P4 at h4; linarith

theorem br_dg4 (F : S0xFac 9 s0x_S24 x) :
    Dg4 x = oblX2 x 4 * ⟪x 2 - x 1, x 5 - x 0⟫ + (oblX6 x 4 - 1) * ⟪x 6 - x 1, x 5 - x 0⟫ -
      oblX0 x 4 * (-⟪x 0 - x 1, x 5 - x 0⟫) := by
  unfold Dg4
  rw [show x 4 - x 6 = B2.b2vec x (oblX0 x 4) (oblX2 x 4) (oblX6 x 4 - 1) by
    unfold B2.b2vec; rw [show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel, A66.coord_eq F 4]; module]
  unfold B2.b2vec
  simp only [inner_add_left, real_inner_smul_left]
  ring

theorem br_dg5 (F : S0xFac 9 s0x_S24 x) :
    Dg5 x = oblX2 x 5 * 0 + oblX6 x 5 * ⟪x 6 - x 1, x 4 - x 0⟫ + (oblX2 x 5 - 1) * ⟪x 2 - x 1, x 4 - x 0⟫ -
      oblX0 x 5 * (-⟪x 0 - x 1, x 4 - x 0⟫) := by
  unfold Dg5
  rw [show x 5 - x 2 = B2.b2vec x (oblX0 x 5) (oblX2 x 5 - 1) (oblX6 x 5) by
    unfold B2.b2vec; rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, A66.coord_eq F 5]; module]
  unfold B2.b2vec
  simp only [inner_add_left, real_inner_smul_left]
  ring

set_option maxHeartbeats 4000000 in
theorem br_raw {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : UVCtx x F s t)
    (h10 : Vq F * (-Gm x 0 1) ≤ -Gm x 1 2 ∧ Uq F * (-Gm x 0 2) ≤ -Gm x 1 2) :
    Raw (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (-Gm x 0 1) (-Gm x 0 2) (-Gm x 1 2) (oblX0 x 4) (oblX2 x 4)
      (oblX6 x 4) (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (Uq F) (Vq F)
      (omega3 x) (WallEdges.mm x) (WallEdges.hh x) := by
  obtain ⟨hL, -, -, hU0, hV0⟩ := h
  have hCR := hL.cr
  have hq := hL.q1
  have hr := hL.r1
  have Tt := M4.type24OfFac F
  obtain ⟨hp0, hr0, g11, g00, i0, j0, k0, e3', hwi, hrow1, hji, hij, -⟩ := A81.ingredients F hCR hq hr
  obtain ⟨-, -, hY, -, -, -, hXY'⟩ := A590.gram_facts F hCR.1
  obtain ⟨-, -, hgX', -⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
  have hgY' := B2.b2gY_pos hCR
  have y := TailK1aClose.yf_obl F 3
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y.2.1]; exact hq
  have hr' : oblX6 x 3 ≤ 1 := by rw [← y.2.2]; exact hr
  have hpq := A11.pq_pr_gt hCR hq hr
  have hpq1 : 1 < oblX0 x 3 + oblX2 x 3 := by have := hpq.1; rw [y.1, y.2.1] at this; exact this
  have hpq2 : 1 < oblX0 x 3 + oblX6 x 3 := by have := hpq.2; rw [y.1, y.2.2] at this; exact this
  have hpw := omega3_mul_X0 F
  have hp3 : 0 < oblX0 x 3 := p3_pos F
  -- facet 3
  have hκ : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith only [F.neg 3 1 (by decide)]
  have hAB : 0 < ⟪F.N 3, x 0 - x 1⟫ - ⟪F.N 3, x 2 - x 1⟫ := by
    rw [F.inner_sub, F.inner_sub, F.zero 3 0 (by decide)]; linarith only [F.neg 3 2 (by decide)]
  have hAC : 0 < ⟪F.N 3, x 0 - x 1⟫ - ⟪F.N 3, x 6 - x 1⟫ := by
    rw [F.inner_sub, F.inner_sub, F.zero 3 0 (by decide)]; linarith only [F.neg 3 6 (by decide)]
  have hUA : Uq F * ⟪F.N 3, x 0 - x 1⟫ = ⟪F.N 3, x 2 - x 1⟫ := div_mul_cancel₀ _ hκ.ne'
  have hVA : Vq F * ⟪F.N 3, x 0 - x 1⟫ = ⟪F.N 3, x 6 - x 1⟫ := div_mul_cancel₀ _ hκ.ne'
  have hU1 : Uq F < 1 := by
    by_contra hn; push Not at hn
    linarith only [hUA, hAB, mul_nonneg (sub_nonneg.2 hn) hκ.le]
  have hV1 : Vq F < 1 := by
    by_contra hn; push Not at hn
    linarith only [hVA, hAC, mul_nonneg (sub_nonneg.2 hn) hκ.le]
  have fr : ∀ v : Fin 7, v ∈ s0x_S24 3 → oblX0 x v + oblX2 x v * Uq F + oblX6 x v * Vq F = 1 := by
    intro v hv
    have E := P4c.n3_frame_eqs F v hv
    apply mul_right_cancel₀ hκ.ne'; linear_combination E + oblX2 x v * hUA + oblX6 x v * hVA
  have e3 := fr 3 (by decide)
  have e4 := fr 4 (by decide)
  have e5 := fr 5 (by decide)
  -- caps and gram
  have hcap4 := JE.cap4v hCR hr
  have hcap5 := cap5v hCR hq
  have hmu : 0 ≤ A84.muCap x := by
    unfold A84.muCap
    apply div_nonneg
    · exact add_nonneg (mul_nonneg (by linarith) i0) (mul_nonneg (by linarith) j0)
    · rw [neg_sq]; exact hXY'.le
  have c4 := A84.cap126_4 F hCR hq hr hL.res hL.s1 hL.t1 hL.tau hCR.2.1.1.2.2.2.1
  have c5 := A84.cap126_5 F hCR hq hr hL.res hL.s1 hL.t1 hL.tau hCR.2.1.1.2.2.2.1
  have ha : 0 < oblX0 x 4 := Tt.X0_pos (v := 4) (by decide)
  have hd : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
  obtain ⟨hm, hh, -, -⟩ := A84.lam_range F hCR hq hr
  have hmh := Rows.m_add_h (x := x)
  have hwj := A46.cap_first hCR hq hr e3'
  have hnb := br_nb F hCR hq hr hL.res
  have hnf := br_nf F hCR hq hr hL.res
  have hq5 := q_lt F
  have hq4 := q_lt4 F
  have a6 := B2.a20row_m hCR hq hr hL.res
  have a6' := (a20row hCR hq hr hL.res).2
  have hJ : 0 ≤ A59.J8 F := by
    unfold A59.J8
    exact div_nonneg hL.j8 (neg_pos.2 (F.neg 8 1 (by decide))).le
  have K := A61.k8_nonpos F hJ
  unfold A59.K8 at K
  have K2 := A61.k8_nonpos (Sym.sym24 F) (P4c.j8m_of_j6 F hL.j6)
  unfold A59.K8 at K2
  rw [(A61.obl_m F 4 5 rfl).1, (A61.obl_m F 3 3 rfl).1, (A61.obl_m F 4 5 rfl).2.2,
    (A61.obl_m F 3 3 rfl).2.2] at K2
  have hD := br_delta F
  have Tb := Tt.X2_pos (v := 4) (by decide)
  have Tc := Tt.X6_pos (v := 4) (by decide)
  have Te := Tt.X2_pos (v := 5) (by decide)
  have Tf := Tt.X6_pos (v := 5) (by decide)
  have f1 : (-Gm x 0 1) ^ 2 < Gm x 0 0 * Gm x 1 1 := by rw [neg_sq]; linarith only [hgX']
  have f2 : (-Gm x 0 2) ^ 2 < Gm x 0 0 * Gm x 2 2 := by rw [neg_sq]; linarith only [hgY']
  have f3 : oblX0 x 4 + oblX2 x 4 * Uq F + oblX6 x 4 * Vq F = 1 := e4
  refine ⟨g00, g11, hY, i0, j0, k0, f1, f2, ha, Tb, Tc, hd, Te, Tf, hp3,
    hq', hr', by linarith only [y, hpq], by linarith only [y, hpq], hL.p1, hU0, hV0, hU1, hV1, by linarith only [e4],
      by linarith only [e5], by linarith only [e3],
    by linarith only [hpw], by linarith only [hcap4], by linarith only [hcap5], hji, hij,
    by linarith only [c4, mul_nonneg ha.le hmu], by linarith only [c5, mul_nonneg hd.le hmu],
    hm, hh, by linarith only [hmh, hpw], by linarith only [hnb], by linarith only [hnf], by linarith only [hq4], by linarith only [hq5],
    by linarith only [a6], by linarith only [a6'], by linarith only [K], by linarith only [K2], ?_, h10.1, h10.2⟩
  have eqD : (1 - Uq F) * (oblX6 x 5 * oblX2 x 4 - oblX6 x 4 * oblX2 x 5) =
      oblX6 x 5 * (oblX2 x 4 - (1 - oblX0 x 4)) - oblX6 x 4 * (oblX2 x 5 - (1 - oblX0 x 5)) := by
    linear_combination (-(oblX6 x 5)) * e4 + (oblX6 x 4) * e5
  have hneg : (1 - Uq F) * (oblX6 x 5 * oblX2 x 4 - oblX6 x 4 * oblX2 x 5) < 0 := by rw [eqD]; linarith only [hD]
  linarith only [neg_of_mul_neg_right hneg (sub_pos.2 hU1).le]

theorem part11a_proof : Part11a_Double := by
  intro x F s t h hD4 hD5
  have R := br_raw h ⟨UV10.k_ge_Vi h, UV10.k_ge_Uj h⟩
  obtain ⟨hE0, hD0, hF0, hE1, hD1, hF1, -, -, -⟩ := B2.b2_frameEq F
  have hP5 := B2.b2_p5 F h.1.p5
  have hP4 := br_p4 F h.1.p4
  rw [br_dg4 F] at hD4
  rw [br_dg5 F] at hD5
  exact double_false R hE0 hD0 hF0 hE1 hD1 hF1 (by linarith [hP4]) (by linarith [hP5]) (by linarith [hD4])
    (by linarith [hD5])

end Minimality.LeafB.P11aB
