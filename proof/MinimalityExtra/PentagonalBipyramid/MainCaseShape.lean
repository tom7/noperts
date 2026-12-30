module

public import MinimalityExtra.PentagonalBipyramid.FiveRows
public import MinimalityExtra.PentagonalBipyramid.Cases
public import MinimalityExtra.StoppedWallShape
public import MinimalityExtra.BipyramidWithTwoRowsAtAFaceView
public import MinimalityExtra.BipyramidWithAFarViewAlongAnApexEdge

/-!
# From the main case to the shape of the five inequalities

A solid of the main case of the bipyramid over a pentagon that is not locally Rupert, whose first view has its signs
(`R ell + b s1 < m`), with `b s0 < H + m`, gives a `FiveRows.Shape` and a `FiveRows.Solution`.
-/

@[expose] public section

namespace MinimalityExtra.PentagonalBipyramid.OpenShape

open MinimalityExtra MinimalityExtra.PentagonalBipyramid MinimalityExtra.PentagonalBipyramid.FiveRows
open MinimalityExtra.FiveWrongOrders (Loc)

/-- After the two rows of the metric: at `y ≥ 1` the point `x` is beyond `n (1 - D)`, with `D = beta - n`. -/
theorem beyond {n y beta x r q sig v l J B g : ℝ} (n0 : 0 < n) (y1 : 1 ≤ y) (x0 : 0 < x) (r0 : 0 ≤ r) (e0 : 0 < beta - n - y * r)
    (xy : x * n < y * (1 + r)) (J0 : 0 < J) (B0 : 0 ≤ B) (hJ : J = (1 + x) * B + g) (hg : g = n - x + y * r)
    (sig0 : 0 ≤ sig) (v0 : 0 ≤ v) (vn : v < n) (l0 : 0 ≤ l)
    (S1 : (1 + x) * q + (beta - x) * sig ≤ beta - n - y * r)
    (S2 : (beta + l) * (n + y * (1 + r)) ≤ (n - v) *
      ((n + y * (1 + r)) + (beta - n - y * r) * (1 + (1 + beta) * x / J) + (y - 1) * ((1 + beta) * x / J * q - l)
        - (1 + beta) * x / J * (beta + y) * sig))
    (S3 : (1 - l) * (n - v) ≤ (1 + beta) * x * B / J * (1 + q - sig)) : n * (1 - (beta - n)) < x := by
  by_contra! h
  obtain ⟨D, hD⟩ : ∃ D, D = beta - n := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = beta - n - y * r := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = n - v := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = e / (1 + x) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 1 + beta := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = D + beta * r := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = y * F + v * (beta + y) + (y * (d + (1 + r)) + v) * l := ⟨_, rfl⟩
  have y0 : 0 < y := by linarith
  have T0 : 0 < 1 + x := by linarith
  have e0' : 0 < e := he ▸ e0
  have yr : 0 ≤ y * r := mul_nonneg y0.le r0
  have D0 : 0 < D := by linarith
  have eD : e ≤ D := by linarith
  have beta0 : 0 < beta := by linarith
  have d0 : 0 < d := by linarith
  have dn : d ≤ n := by linarith
  have a0 : 0 < a := by linarith
  rw [← hD] at h
  have nD := mul_pos n0 D0
  have xn : x < n := by linarith
  have bx : x ≤ beta := by linarith
  have Q0 : 0 < Q := hQ ▸ div_pos e0' T0
  have QT : Q * (1 + x) = e := by rw [hQ, div_mul_cancel₀ _ T0.ne']
  have qQ : q ≤ Q := by
    have := mul_nonneg (sub_nonneg.2 bx) sig0
    rw [hQ, le_div_iff₀ T0, he]; linarith
  -- the second row
  have h1 : J * A ≤ x * a * d * (Q * (x + y)) := by
    have m := mul_le_mul_of_nonneg_left S2 J0.le
    have key : J * ((n - v) * ((n + y * (1 + r)) + (beta - n - y * r) * (1 + (1 + beta) * x / J) + (y - 1) * ((1 + beta) * x / J * q - l)
        - (1 + beta) * x / J * (beta + y) * sig)) - J * ((beta + l) * (n + y * (1 + r)))
        = x * a * d * (e + (y - 1) * q - (beta + y) * sig) - J * A := by
      subst hA hF hD ha hd he; field_simp; ring
    have le : e + (y - 1) * q - (beta + y) * sig ≤ Q * (x + y) := by
      have h2 := mul_le_mul_of_nonneg_left qQ (show 0 ≤ y - 1 by linarith)
      have h3 := mul_nonneg (show 0 ≤ beta + y by linarith) sig0
      have e1 : Q * (x + y) = Q * (1 + x) + (y - 1) * Q := by ring
      linarith
    have := mul_le_mul_of_nonneg_left le (mul_nonneg (mul_nonneg x0.le a0.le) d0.le)
    linarith
  obtain ⟨W, hW⟩ : ∃ W, W = x * a * (1 + Q) - d * (1 - l) * (1 + x) := ⟨_, rfl⟩
  have h2 : x * a * g * (1 + Q) ≤ J * W := by
    have h3 : J * ((1 - l) * d) ≤ a * x * B * (1 + Q) := by
      have m := mul_le_mul_of_nonneg_left S3 J0.le
      rw [← hd, ← ha] at m
      have e1 : J * (a * x * B / J * (1 + q - sig)) = a * x * B * (1 + q - sig) := by field_simp
      rw [e1] at m
      refine m.trans (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg a0.le x0.le) B0))
    have m := mul_le_mul_of_nonneg_right h3 T0.le
    have e1 : a * x * B * (1 + Q) * (1 + x) = x * a * (1 + Q) * (J - g) := by rw [hJ]; ring
    rw [e1] at m
    rw [hW]; linarith
  have gnD : n * D ≤ g := by linarith
  have g0 : 0 < g := nD.trans_le gnD
  have W0 : 0 < W := pos_of_mul_pos_right ((mul_pos (mul_pos (mul_pos x0 a0) g0) (by linarith : 0 < 1 + Q)).trans_le h2) J0.le
  have A0 : 0 ≤ A := by
    have F0 : 0 ≤ F := by have := mul_nonneg beta0.le r0; linarith
    have := mul_nonneg y0.le F0
    have := mul_nonneg v0 (show 0 ≤ beta + y by linarith)
    have := mul_nonneg (add_nonneg (mul_nonneg y0.le (show 0 ≤ d + (1 + r) by linarith)) v0) l0
    linarith
  have h4 : (1 + Q) * g * A ≤ d * (Q * (x + y)) * W := by
    have m1 := mul_le_mul_of_nonneg_left h2 A0
    have m2 := mul_le_mul_of_nonneg_right h1 W0.le
    refine le_of_mul_le_mul_left ?_ (mul_pos x0 a0)
    linarith
  have eW : W = x * (a * Q + D) - (n - x) + (v + d * l) * (1 + x) := by subst hW hd ha hD; ring
  have gne : n * e ≤ g := (mul_le_mul_of_nonneg_left eD n0.le).trans gnD
  have cv : d * e * (x + y) ≤ g * (beta + y) := by
    have h5 : d * (x + y) ≤ n * (beta + y) := mul_le_mul dn (by linarith) (by linarith) n0.le
    have := mul_le_mul_of_nonneg_left h5 e0'.le
    have := mul_le_mul_of_nonneg_right gne (show 0 ≤ beta + y by linarith)
    linarith
  have cl : d * d * e * (x + y) ≤ g * (y * (d + (1 + r)) + v) := by
    have h5 : d * (x + y) ≤ y * (d + (1 + r)) := by
      have := mul_le_mul_of_nonneg_right dn x0.le
      linarith
    have h6 := mul_le_mul dn h5 (mul_nonneg d0.le (by linarith)) n0.le
    have := mul_le_mul_of_nonneg_left h6 e0'.le
    have := mul_le_mul gne (show y * (d + (1 + r)) ≤ y * (d + (1 + r)) + v by linarith)
      (mul_nonneg y0.le (by linarith)) g0.le
    linarith
  have h6 : (1 + Q) * g * (y * F) ≤ d * (Q * (x + y)) * (x * (a * Q + D) - (n - x)) := by
    have gQ : g ≤ (1 + Q) * g := le_mul_of_one_le_left g0.le (by linarith)
    have tv : d * (Q * (x + y)) * (v * (1 + x)) ≤ (1 + Q) * g * (v * (beta + y)) := by
      have m := mul_le_mul_of_nonneg_left (cv.trans (mul_le_mul_of_nonneg_right gQ (by linarith))) v0
      have e1 : d * (Q * (x + y)) * (v * (1 + x)) = v * (d * e * (x + y)) := by rw [← QT]; ring
      linarith
    have tl : d * (Q * (x + y)) * (d * l * (1 + x)) ≤ (1 + Q) * g * ((y * (d + (1 + r)) + v) * l) := by
      have m := mul_le_mul_of_nonneg_left (cl.trans (mul_le_mul_of_nonneg_right gQ
        (add_nonneg (mul_nonneg y0.le (by linarith)) v0))) l0
      have e1 : d * (Q * (x + y)) * (d * l * (1 + x)) = l * (d * d * e * (x + y)) := by rw [← QT]; ring
      linarith
    rw [eW, hA] at h4
    linarith
  have h7 : x * (a * Q + D) - (n - x) ≤ x * D := by
    have h8 : x * a * Q ≤ n - x := by
      have h9 : x * a * D ≤ (n - x) * (1 + x) := by
        have h10 : x * (1 + D) ≤ n := by
          have := mul_le_mul_of_nonneg_right h (show 0 ≤ 1 + D by linarith)
          have := mul_nonneg n0.le (mul_nonneg D0.le D0.le)
          linarith
        have m1 := mul_le_mul_of_nonneg_right h10 D0.le
        have m2 := mul_le_mul_of_nonneg_right (show n * D ≤ n - x by linarith) T0.le
        have e1 : a = 1 + n + D := by linarith
        rw [e1]; linarith
      refine le_of_mul_le_mul_right ?_ T0
      have e1 : x * a * Q * (1 + x) = x * a * e := by rw [← QT]; ring
      have := mul_le_mul_of_nonneg_left eD (mul_nonneg x0.le a0.le)
      linarith
    linarith
  have h11 : (1 + Q) * g * (y * F) ≤ n * (Q * (x + y)) * (x * D) := by
    have q0' : 0 ≤ Q * (x + y) := mul_nonneg Q0.le (by linarith)
    exact h6.trans ((mul_le_mul_of_nonneg_left h7 (mul_nonneg d0.le q0')).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dn q0') (mul_pos x0 D0).le))
  have F0 : 0 < F := by have := mul_nonneg beta0.le r0; linarith
  have Tg : (n + 1) * x * D ≤ (1 + x) * g := by
    have m1 := mul_le_mul_of_nonneg_right xn.le D0.le
    have m2 := mul_le_mul_of_nonneg_left (show n * D ≤ n - x by linarith) x0.le
    have m3 := mul_le_mul_of_nonneg_left (show n - x ≤ g by linarith) T0.le
    linarith
  have h12 : (n + 1) * (y * F) ≤ n * e * (x + y) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos x0 D0)
    have m1 := mul_le_mul_of_nonneg_right Tg (mul_nonneg y0.le F0.le)
    have m2 := mul_le_mul_of_nonneg_left h11 T0.le
    have m3 : (1 + x) * g * (y * F) ≤ (1 + x) * ((1 + Q) * g * (y * F)) := by
      have := mul_nonneg (mul_nonneg T0.le Q0.le) (mul_nonneg g0.le (mul_nonneg y0.le F0.le))
      linarith
    have e1 : (1 + x) * (n * (Q * (x + y)) * (x * D)) = n * e * (x + y) * (x * D) := by rw [← QT]; ring
    linarith
  have h13 : (n + (1 + r)) * e ≤ (n + 1) * F := by
    have m1 := mul_le_mul_of_nonneg_left eD (show 0 ≤ n + (1 + r) by linarith)
    have m2 := mul_nonneg r0 (show 0 ≤ (n + 1) * beta - D by have := mul_nonneg n0.le beta0.le; linarith)
    have e1 : (n + 1) * F = (n + (1 + r)) * D + r * ((n + 1) * beta - D) := by rw [hF]; ring
    linarith
  have h14 := mul_le_mul_of_nonneg_left h13 y0.le
  have h15 := mul_lt_mul_of_pos_right (show n * (x + y) < y * (n + (1 + r)) by linarith) e0'
  linarith

/-- If the test at the far end `n` of the height fails, then it fails at the near end `h`. -/
theorem endpoint {S p beta g U a Br x n h : ℝ} (S0 : 0 < S) (p0 : 0 < p) (beta0 : 0 < beta) (g0 : 0 < g) (x0 : 0 < x)
    (a0 : 0 < a) (h0 : 0 < h) (hn : h ≤ n) (e : h * U - beta * g = x * (beta * S - a * h))
    (hfail : (1 + p) * S * (n * U - beta * g) ≤ Br * max (a * n) (S * beta)) :
    (1 + p) * S * (h * U - beta * g) ≤ Br * max (a * h) (S * beta) := by
  have n0 : 0 < n := h0.trans_le hn
  have P : 0 < (1 + p) * S := mul_pos (by linarith) S0
  have bg : 0 < beta * g := mul_pos beta0 g0
  rcases le_or_gt 0 Br with B | B
  · have m1 : (h * U - beta * g) * n ≤ (n * U - beta * g) * h := by
      have := mul_le_mul_of_nonneg_left hn bg.le
      linarith
    have m2 : max (a * n) (S * beta) * h ≤ max (a * h) (S * beta) * n := by
      rw [max_mul_of_nonneg _ _ h0.le]
      refine max_le ?_ ?_
      · have := mul_le_mul_of_nonneg_right (le_max_left (a * h) (S * beta)) n0.le
        linarith
      · exact mul_le_mul (le_max_right _ _) hn h0.le ((mul_pos a0 h0).le.trans (le_max_left _ _))
    refine le_of_mul_le_mul_right ?_ n0
    have k1 := mul_le_mul_of_nonneg_left m1 P.le
    have k2 := mul_le_mul_of_nonneg_right hfail h0.le
    have k3 := mul_le_mul_of_nonneg_left m2 B
    linarith
  · have neg : n * U - beta * g < 0 := by
      have : Br * max (a * n) (S * beta) < 0 := mul_neg_of_neg_of_pos B ((mul_pos a0 n0).trans_le (le_max_left _ _))
      by_contra! c
      have := mul_nonneg P.le c
      linarith
    have neg' : h * U - beta * g < 0 := by
      rcases le_or_gt 0 U with u | u
      · have := mul_le_mul_of_nonneg_right hn u
        linarith
      · have := mul_neg_of_pos_of_neg h0 u
        linarith
    have lt : beta * S < a * h := by
      by_contra! c
      have := mul_nonneg x0.le (sub_nonneg.2 c)
      linarith
    have lt' : beta * S < a * n := lt.trans_le (mul_le_mul_of_nonneg_left hn a0.le)
    rw [max_eq_left (show S * beta ≤ a * h by linarith)]
    rw [max_eq_left (show S * beta ≤ a * n by linarith)] at hfail
    have k : (1 + p) * S * (U * n - beta * g) ≤ Br * a * n := by linarith
    have k2 : (1 + p) * S * (h * U - beta * g) * n ≤ (1 + p) * S * (n * U - beta * g) * h := by
      have := mul_le_mul_of_nonneg_left hn (mul_nonneg P.le bg.le)
      linarith
    refine le_of_mul_le_mul_right ?_ n0
    have k3 := mul_le_mul_of_nonneg_right hfail h0.le
    linarith

/-- The three side conditions of the far view along an apex edge, from `U > a p x`, `x > n (1 - D)` and the row at the short edge. -/
theorem sides {n y beta b x t p r j m : ℝ} (n0 : 0 < n) (x0 : 0 < x) (t0 : 0 < t) (p0 : 0 < p) (r0 : 0 < r) (j0 : 0 < j)
    (y0 : 0 < y) (hm : m = n + t) (mb : m ≤ b) (nb : n < beta) (pbeta : p * beta < 1) (tp : t ≤ p * n)
    (xy : x * m < y * (1 + r)) (jx : j * y < x) (U : (1 + beta) * p * x < beta - x) (far : n * (1 - (beta - n)) < x)
    (F : beta - n + beta * r < p * b * n) :
    n + t < beta * (1 + r + p * t) ∧ j * (t - (beta - n)) < r + p * t ∧ r + p * t ≤ p * b := by
  obtain ⟨D, hD⟩ : ∃ D, D = beta - n := ⟨_, rfl⟩
  have D0 : 0 < D := by linarith
  have beta0 : 0 < beta := by linarith
  have pn : p * n < 1 := (mul_le_mul_of_nonneg_left nb.le p0.le).trans_lt pbeta
  have t1 : t < 1 := tp.trans_lt pn
  have key : t < D * (1 + t) ∧ p * (p * n) < 1 := by
    rcases le_or_gt 1 D with d1 | d1
    · have := mul_le_mul_of_nonneg_right d1 (show 0 ≤ 1 + t by linarith)
      have pp : p ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (show 1 ≤ beta by linarith) p0.le
        linarith
      have := mul_le_mul_of_nonneg_right pp (mul_pos p0 n0).le
      exact ⟨by linarith, by linarith⟩
    · have ap : 0 < (1 + beta) * p := mul_pos (by linarith) p0
      have h1 : n * (1 - D) * (1 + (1 + beta) * p) < beta := by
        have := mul_lt_mul_of_pos_right (hD ▸ far) (show 0 < 1 + (1 + beta) * p by linarith)
        linarith
      have h3 : n * ((1 + beta) * p) < D * (1 + n + n * ((1 + beta) * p)) := by
        have e : beta = n + D := by linarith
        rw [e] at h1 ⊢; linarith
      have h2 : p * n < D * (1 + p * n) := by
        by_contra! c
        have m1 := mul_le_mul_of_nonneg_right c (show 0 ≤ 1 + n + n * ((1 + beta) * p) by
          have := mul_pos n0 ap
          linarith)
        have m2 := mul_lt_mul_of_pos_right h3 (show 0 < 1 + p * n by have := mul_pos p0 n0; linarith)
        have m3 : p * n * (1 + n + n * ((1 + beta) * p)) ≤ n * ((1 + beta) * p) * (1 + p * n) := by
          have := mul_nonneg (mul_pos p0 n0).le (sub_nonneg.2 (show n ≤ beta from nb.le))
          linarith
        linarith
      have h5 : t * (1 - D) ≤ p * n * (1 - D) := mul_le_mul_of_nonneg_right tp (by linarith)
      refine ⟨by linarith, ?_⟩
      by_contra! big
      have pD : p * D < 1 - p * n := by
        have e : p * D = p * beta - p * n := by rw [hD]; ring
        linarith
      obtain ⟨a, ha⟩ : ∃ a, a = 1 + beta := ⟨_, rfl⟩
      rw [← ha] at h3 ap
      have a0 : 0 < a := by linarith
      have W0 : 0 < 1 + n + n * (a * p) := by have := mul_pos n0 ap; linarith
      have m1 := mul_lt_mul_of_pos_left h3 p0
      have m2 := mul_lt_mul_of_pos_right pD W0
      have m3 := mul_le_mul_of_nonneg_left big a0.le
      have m4 := mul_le_mul_of_nonneg_left (show 1 + n ≤ a by linarith) (show 0 ≤ 1 - p * n by linarith)
      have m5 := mul_pos a0 (mul_pos (mul_pos p0 n0) (mul_pos p0 n0))
      linarith
  obtain ⟨Dt, ppn⟩ := key
  have pt1 : p * t < 1 := (mul_le_mul_of_nonneg_left tp p0.le).trans_lt ppn
  have tD : t - D < t * t := by
    have := mul_le_mul_of_nonneg_right (show t - D ≤ t * D by linarith) t0.le
    have := mul_pos (mul_pos t0 t0) t0
    by_contra! c
    have m := mul_le_mul_of_nonneg_right c (show 0 ≤ 1 + t by linarith)
    linarith
  have tt : t * t ≤ t * (p * n) := mul_le_mul_of_nonneg_left tp t0.le
  refine ⟨?_, ?_, ?_⟩
  · have h1 : t * (p * n) ≤ beta * (p * t) := by
      have := mul_le_mul_of_nonneg_left nb.le (mul_pos p0 t0).le
      linarith
    have h2 := mul_pos beta0 r0
    have e : beta * (1 + r + p * t) - (n + t) = D + beta * r + beta * (p * t) - t := by rw [hD]; ring
    linarith
  · rw [← hD]
    have jn : j * n < 1 + r := by
      refine lt_of_mul_lt_mul_right ?_ y0.le
      have h1 := mul_le_mul_of_nonneg_right jx.le n0.le
      have h2 := mul_le_mul_of_nonneg_left (show n ≤ m by linarith) x0.le
      linarith
    have h3 := mul_le_mul_of_nonneg_left (tD.le.trans tt) j0.le
    have h4 := mul_lt_mul_of_pos_right jn (mul_pos p0 t0)
    have h5 := mul_le_mul_of_nonneg_left pt1.le r0.le
    linarith
  · have tb : t ≤ p * b := tp.trans (mul_le_mul_of_nonneg_left (by linarith) p0.le)
    have h1 : t < D * (1 + p * b) := Dt.trans_le (mul_le_mul_of_nonneg_left (by linarith) D0.le)
    have h2 : p * t * beta ≤ t := by
      have := mul_le_mul_of_nonneg_left pbeta.le t0.le
      linarith
    have h3 := mul_le_mul_of_nonneg_left nb.le (mul_pos p0 (show 0 < b by linarith)).le
    refine le_of_mul_le_mul_right ?_ beta0
    have e : D + beta * r < p * b * n := by rw [hD]; exact F
    have e2 : p * b * beta = p * b * n + p * b * D := by rw [hD]; ring
    linarith

/-- A `z` below the upper bound that meets the lower bounds of the far view. `F = (R + p t) / (1 + p b)` and `z0 = b (s0 - s1)`. -/
theorem choose {Wn Wd R t m a G F z0 H rho : ℝ} (Wn0 : 0 < Wn) (Wd0 : 0 ≤ Wd) (m0 : 0 < m) (G0 : 0 < G) (G1 : G < 1)
    (am : m < a) (L1 : (R - t) * Wd < Wn) (L2 : (H - t - z0) * Wd < Wn) (nI : a * Wd < G * (Wn + m * Wd))
    (z0r : z0 ≤ rho) (nII : 0 < Wn + (2 * m - a) * Wd → m * (a - m) * Wd < (F - t - rho) * (Wn + (2 * m - a) * Wd)) :
    ∃ z, 0 < z ∧ R - t < z ∧ H - t - z0 < z ∧ a < (m + z) * G ∧ z * Wd < Wn ∧ t + z0 + m * (a - m) / (z + 2 * m - a) < F := by
  have Jw : 0 < Wn + (2 * m - a) * Wd := by
    have mW := mul_nonneg m0.le Wd0
    have h1 := mul_le_mul_of_nonneg_right G1.le (show 0 ≤ Wn + m * Wd by linarith)
    linarith
  have S := nII Jw
  obtain ⟨E, hE⟩ : ∃ E, E = F - t - z0 := ⟨_, rfl⟩
  have SE : m * (a - m) * Wd < E * (Wn + (2 * m - a) * Wd) := by
    have := mul_le_mul_of_nonneg_right (show F - t - rho ≤ E by linarith) Jw.le
    linarith
  -- each lower bound is below the upper bound
  have key : ∀ α β' : ℝ, 0 < α → β' * Wd < α * Wn → ∀ᶠ z in (if Wd = 0 then Filter.atTop else nhdsWithin (Wn / Wd) (Set.Iio (Wn / Wd))), β' < α * z := by
    intro α β' α0 h
    split_ifs with w
    · filter_upwards [Filter.eventually_gt_atTop (β' / α)] with z hz
      rw [div_lt_iff₀ α0] at hz
      linarith
    · have w0 : 0 < Wd := lt_of_le_of_ne Wd0 (Ne.symm w)
      have : β' / α < Wn / Wd := by rw [div_lt_div_iff₀ α0 w0]; linarith
      filter_upwards [Ioo_mem_nhdsLT this] with z hz
      have := hz.1
      rw [div_lt_iff₀ α0] at this
      linarith
  have NB : (if Wd = 0 then Filter.atTop else nhdsWithin (Wn / Wd) (Set.Iio (Wn / Wd))).NeBot := by
    split_ifs <;> infer_instance
  have up : ∀ᶠ z in (if Wd = 0 then Filter.atTop else nhdsWithin (Wn / Wd) (Set.Iio (Wn / Wd))), z * Wd < Wn := by
    split_ifs with w
    · exact Filter.Eventually.of_forall fun z => by rw [w, mul_zero]; exact Wn0
    · have w0 : 0 < Wd := lt_of_le_of_ne Wd0 (Ne.symm w)
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (lt_div_iff₀ w0).1 hz
  have E0 : 0 < E := pos_of_mul_pos_left ((mul_nonneg (mul_nonneg m0.le (sub_nonneg.2 am.le)) Wd0).trans_lt SE) Jw.le
  have k1 := key 1 0 one_pos (by linarith)
  have k2 := key 1 (R - t) one_pos (by linarith)
  have k3 := key 1 (H - t - z0) one_pos (by linarith)
  have k4 := key G (a - G * m) G0 (by linarith)
  have k5 := key E (m * (a - m) - E * (2 * m - a)) E0 (by linarith)
  have k6 := key 1 (a - 2 * m) one_pos (by linarith)
  obtain ⟨z, ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩⟩ := (k1.and k2 |>.and k3 |>.and k4 |>.and k5 |>.and k6 |>.and up).exists
  have den : 0 < z + 2 * m - a := by linarith
  refine ⟨z, by linarith, by linarith, by linarith, by linarith, h7, ?_⟩
  have : m * (a - m) / (z + 2 * m - a) < E := by rw [div_lt_iff₀ den]; linarith
  linarith

/-- The first view `ell p + b e - m g` has its signs. -/
def FirstView (N : Nums) : Prop := (N.f - N.d * N.s1) / (1 - N.i) * ((N.b - N.m) * N.J / (N.c + N.k - 1)) + N.b * N.s1 < N.m

/-- The six rows of the criterion in the letters of the shape (the translation to `FiveRows`,
without the structure `Shape`). -/
theorem rows_of_criterion {n y beta b x t p r : ℝ} (n0 : 0 < n) (y0 : 0 < y) (beta0 : 0 < beta) (t0 : 0 < t) (p0 : 0 < p)
    (b1 : 1 ≤ b) (x0 : 0 < x) (yb : y ≤ b) (H2 : t ≤ p * n) (Rpn : p * n < 1 + r) (H1' : x * (n + t) + t < y * (1 + r))
    {a m i d f J c k s1 R ell I ep lam kap de q l sig v X W : ℝ} (hx : x = b * J / c)
    (hy : y = b * (1 - J) / c) (ht : t = b * s1) (hr : r = R - 1) (hbeta : beta = a - 1)
    (hn : n = m - b * s1) (c0 : 0 < c) (i1 : i < 1) (ck : 1 < c + k)
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (hR : (1 - i) * R = f - d * s1)
    (hl : ell * (c + k - 1) = (b - m) * J) (hI : I * J = 1 - c - k) (hep : ep * b = c * (a - 1 - m) - b * (J + k - 1))
    (hlam : lam * b = J * b + c) (hkap : kap * b = k * b + m * c) (hde : de = b - m - I)
    (hW : de * kap * W = (a + de) * ep + (1 - lam) * (a * q - de * l) - a * (ep + kap) * sig)
    (l0 : 0 ≤ l) (v0 : 0 ≤ v) (vn : v < m - b * s1) (hX : X * (a - 1 + l) = (1 - l) * (m - b * s1 - v))
    (r1 : lam * q + (ep + kap - 1) * sig ≤ ep) (r2 : a - 1 + l ≤ (m - b * s1 - v) * (1 + W))
    (r3 : (1 + ell) * (1 - l) * (m - b * s1 - v) ≤ a * ell * (1 + q - sig))
    (r4 : 1 ≤ b → (b * s1 + v) * (m * (a - 1 + l) - (b - 1) * (1 - l) * (m - b * s1 - v))
      ≤ a * (q + (a - 1) * sig - (a - 1 - m)) * (m - b * s1 - v))
    (r6 : b * s1 * m * (R - p * v - X) ≤ (R - b * s1) * (b * s1 + v) * ((1 + p * b) * X - (R + p * (b * s1))))
    (r7 : J * a * (q * (R + (m - b * s1)) + ((a - 1) * R - (m - b * s1)) * sig) ≤
        (k - J * m) * (R + (m - b * s1)) * l + ((a - 1) * R - (m - b * s1)) * (J * (a - m) + k)) :
    v < n ∧ l < 1 ∧
    (1 + x) * q + (beta - x) * sig ≤ beta - n - y * r ∧
    (beta + l) * (n + y * (1 + r)) ≤ (n - v) *
      ((n + y * (1 + r)) + (beta - n - y * r) * (1 + (1 + beta) * x / ((1 + x) * (b - (n + t)) + (n - x + y * r)))
        + (y - 1) * ((1 + beta) * x / ((1 + x) * (b - (n + t)) + (n - x + y * r)) * q - l)
        - (1 + beta) * x / ((1 + x) * (b - (n + t)) + (n - x + y * r)) * (beta + y) * sig) ∧
    (1 - l) * (n - v) ≤ (1 + beta) * x * (b - (n + t)) / ((1 + x) * (b - (n + t)) + (n - x + y * r)) * (1 + q - sig) ∧
    (1 + beta) * (n - v) * (beta - (n + t)) + (t + v) * ((n + t) * (beta + l) - (b - 1) * (1 - l) * (n - v))
      ≤ (1 + beta) * (n - v) * (q + beta * sig) ∧
    t * (n + t) * ((1 + r - p * v) * (beta + l) - (1 - l) * (n - v))
      ≤ (1 + r - t) * (t + v) * ((1 + p * b) * ((1 - l) * (n - v)) - (1 + r + p * t) * (beta + l)) ∧
    x * (1 + beta) * (q + (beta - n + beta * r) / (1 + r + n) * sig)
      ≤ (y * (1 + r) - x * (n + t) - t) * l
        + (beta - n + beta * r) / (1 + r + n) * (x * (1 + beta - (n + t)) + y * (1 + r) - t) ∧
    0 < (1 + x) * (b - (n + t)) + (n - x + y * r) := by
  have b0 : 0 < b := by linarith
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * hR - es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_pos.2 i1).ne')
  obtain ⟨Xs, hXs⟩ : ∃ Xs, Xs = x + y := ⟨_, rfl⟩
  have Xs0 : 0 < Xs := hXs ▸ add_pos x0 y0
  have cX : c * Xs = b := by rw [hXs, hx, hy]; field_simp; ring
  have JX : J * Xs = x := by
    have : (c * Xs) * J = c * x := by rw [cX, hx]; field_simp
    exact mul_left_cancel₀ c0.ne' (by linear_combination this)
  have eR' : R = 1 + r := by linarith
  have em : m = n + t := by linarith
  have ea : a = 1 + beta := by linarith
  have kX : k * Xs = y * (1 + r) - t := by
    have h1 : k = (1 - J) * (1 + r) - c * s1 := by rw [← eR']; linarith
    have h2 : (1 - J) * Xs = y := by rw [sub_mul, one_mul, JX, hXs]; ring
    have h3 : c * s1 * Xs = t := by rw [ht, ← cX]; ring
    rw [h1, ← h2, ← h3]; ring
  have epX : ep * Xs = beta - n - y * r := by
    refine mul_right_cancel₀ b0.ne' ?_
    have h : ep * Xs * b = (ep * b) * Xs := by ring
    have h2 : (c * (a - 1 - m) - b * (J + k - 1)) * Xs = (c * Xs) * (a - 1 - m) - b * (J * Xs + k * Xs - Xs) := by ring
    rw [h, hep, h2, cX, JX, kX, hXs, ea, em]; ring
  have lamX : lam * Xs = 1 + x := by
    refine mul_right_cancel₀ b0.ne' ?_
    have h : lam * Xs * b = (lam * b) * Xs := by ring
    have h2 : (J * b + c) * Xs = (J * Xs) * b + c * Xs := by ring
    rw [h, hlam, h2, JX, cX]; ring
  have kapX : kap * Xs = n + y * (1 + r) := by
    refine mul_right_cancel₀ b0.ne' ?_
    have h : kap * Xs * b = (kap * b) * Xs := by ring
    have h2 : (k * b + m * c) * Xs = (k * Xs) * b + m * (c * Xs) := by ring
    rw [h, hkap, h2, kX, cX, em]; ring
  have eB : b - m = b - (n + t) := by rw [em]
  obtain ⟨Jb, hJb⟩ : ∃ Jb, Jb = (1 + x) * (b - (n + t)) + (n - x + y * r) := ⟨_, rfl⟩
  have H0 : 0 < y * (1 + r) - x * (n + t) - t := by linarith
  have Jb0 : 0 < Jb := by
    have e : Jb = x * (b - 1) + (b - y) + (y * (1 + r) - x * (n + t) - t) := by rw [hJb]; ring
    have := mul_nonneg x0.le (sub_nonneg.2 b1)
    linarith
  have deX : de * x = Jb := by
    have h1 : I * x = Xs - b - (y * (1 + r) - t) := by
      have h : I * J * Xs = (1 - c - k) * Xs := by rw [hI]
      have h2 : I * J * Xs = I * (J * Xs) := by ring
      have h3 : (1 - c - k) * Xs = Xs - c * Xs - k * Xs := by ring
      rw [h2, JX, h3, cX, kX] at h; exact h
    rw [hde, sub_mul, h1, hJb, hXs, em]; ring
  have de0 : 0 < de := pos_of_mul_pos_left (deX.symm ▸ Jb0) x0.le
  have vn' : v < n := by rw [hn]; exact vn
  rw [← hn] at hX r2 r3 r4 r7
  have d0 : 0 < n - v := by linarith
  have tR : t < R := by
    have : p * n < 1 + r := Rpn
    rw [eR']; linarith
  have bl : 0 < beta + l := by linarith
  have hX' : X * (beta + l) = (1 - l) * (n - v) := by rw [← hX, ea]; ring
  have r6' : t * (n + t) * ((1 + r - p * v) * (beta + l) - (1 - l) * (n - v))
      ≤ (1 + r - t) * (t + v) * ((1 + p * b) * ((1 - l) * (n - v)) - (1 + r + p * t) * (beta + l)) := by
    have h := mul_le_mul_of_nonneg_right r6 bl.le
    rw [← ht] at h
    rw [← eR', ← em]
    have e1 : t * m * (R - p * v - X) * (beta + l) = t * m * ((R - p * v) * (beta + l) - X * (beta + l)) := by ring
    have e2 : (R - t) * (t + v) * ((1 + p * b) * X - (R + p * t)) * (beta + l)
        = (R - t) * (t + v) * ((1 + p * b) * (X * (beta + l)) - (R + p * t) * (beta + l)) := by ring
    rw [e1, e2, hX'] at h; exact h
  have l1 : l < 1 := by
    by_contra h
    have h1 : (1 - l) * (n - v) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h]) d0.le
    have pv : p * v < 1 + r := lt_of_le_of_lt (mul_le_mul_of_nonneg_left vn'.le p0.le) Rpn
    have m0 : 0 < n + t := by linarith
    have h2 : 0 < t * (n + t) * ((1 + r - p * v) * (beta + l) - (1 - l) * (n - v)) := by
      refine mul_pos (mul_pos t0 m0) ?_
      have := mul_pos (sub_pos.2 pv) bl
      linarith
    have h3 : (1 + p * b) * ((1 - l) * (n - v)) - (1 + r + p * t) * (beta + l) < 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos (add_nonneg one_pos.le (mul_pos p0 b0).le) h1
      have := mul_pos (show 0 < 1 + r + p * t by have := mul_pos p0 t0; linarith) bl
      linarith
    have h4 : (1 + r - t) * (t + v) * ((1 + p * b) * ((1 - l) * (n - v)) - (1 + r + p * t) * (beta + l)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by rw [← eR']; linarith) (by linarith)) h3
    linarith
  have S1 : (1 + x) * q + (beta - x) * sig ≤ beta - n - y * r := by
    have h := mul_le_mul_of_nonneg_right r1 Xs0.le
    have e : (lam * q + (ep + kap - 1) * sig) * Xs = (lam * Xs) * q + (ep * Xs + kap * Xs - Xs) * sig := by ring
    have e2 : beta - n - y * r + (n + y * (1 + r)) - Xs = beta - x := by rw [hXs]; ring
    rw [e, lamX, epX, kapX, e2] at h; exact h
  have S2 : (beta + l) * (n + y * (1 + r)) ≤ (n - v) *
      ((n + y * (1 + r)) + (beta - n - y * r) * (1 + (1 + beta) * x / Jb) + (y - 1) * ((1 + beta) * x / Jb * q - l)
        - (1 + beta) * x / Jb * (beta + y) * sig) := by
    have N0 : 0 < n + y * (1 + r) := add_pos n0 (mul_pos y0 (by linarith))
    have u : (1 + beta) * x / Jb = a / de := by
      rw [← deX, ea]; field_simp
    have hNW : (n + y * (1 + r)) * W = (beta - n - y * r) * (1 + a / de) + (y - 1) * (a / de * q - l) - a / de * (beta + y) * sig := by
      have h1 : (de * kap * W) * Xs = ((a + de) * ep + (1 - lam) * (a * q - de * l) - a * (ep + kap) * sig) * Xs := by rw [hW]
      have h2 : (de * kap * W) * Xs = de * ((kap * Xs) * W) := by ring
      have h3 : ((a + de) * ep + (1 - lam) * (a * q - de * l) - a * (ep + kap) * sig) * Xs
          = (a + de) * (ep * Xs) + (Xs - lam * Xs) * (a * q - de * l) - a * (ep * Xs + kap * Xs) * sig := by ring
      have e4 : Xs - (1 + x) = y - 1 := by rw [hXs]; ring
      have e5 : beta - n - y * r + (n + y * (1 + r)) = beta + y := by ring
      rw [h2, h3, kapX, epX, lamX, e4, e5] at h1
      refine mul_left_cancel₀ de0.ne' ?_
      rw [h1]; field_simp; ring
    have h := mul_le_mul_of_nonneg_right r2 N0.le
    have e1 : a - 1 + l = beta + l := by rw [ea]; ring
    have e2 : (n - v) * (1 + W) * (n + y * (1 + r)) = (n - v) * ((n + y * (1 + r)) + (n + y * (1 + r)) * W) := by ring
    rw [e1, e2, hNW] at h
    rw [u]; linarith
  have S3 : (1 - l) * (n - v) ≤ (1 + beta) * x * (b - (n + t)) / Jb * (1 + q - sig) := by
    have Bg : (c + k - 1) * Xs = b - t - x + y * r := by
      have h : (c + k - 1) * Xs = c * Xs + k * Xs - Xs := by ring
      rw [h, cX, kX, hXs]; ring
    have Bg0 : 0 < b - t - x + y * r := Bg ▸ mul_pos (by linarith) Xs0
    have ellB : ell * (b - t - x + y * r) = (b - (n + t)) * x := by
      have h : (ell * (c + k - 1)) * Xs = ((b - m) * J) * Xs := by rw [hl]
      have h1 : (ell * (c + k - 1)) * Xs = ell * ((c + k - 1) * Xs) := by ring
      have h2 : ((b - m) * J) * Xs = (b - m) * (J * Xs) := by ring
      rw [h1, h2, Bg, JX, eB] at h; exact h
    have e : (1 + ell) * (b - t - x + y * r) = Jb := by
      rw [add_mul, one_mul, ellB, hJb]; ring
    have h := mul_le_mul_of_nonneg_right r3 Bg0.le
    have e1 : (1 + ell) * (1 - l) * (n - v) * (b - t - x + y * r) = (1 - l) * (n - v) * Jb := by rw [← e]; ring
    have e2 : a * ell * (1 + q - sig) * (b - t - x + y * r) = a * (ell * (b - t - x + y * r)) * (1 + q - sig) := by ring
    rw [e1, e2, ellB, ea] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ Jb0]; linarith
  have S4 : (1 + beta) * (n - v) * (beta - (n + t)) + (t + v) * ((n + t) * (beta + l) - (b - 1) * (1 - l) * (n - v))
      ≤ (1 + beta) * (n - v) * (q + beta * sig) := by
    have h := r4 b1
    rw [← ht] at h
    have e1 : a - 1 + l = beta + l := by rw [ea]; ring
    have e2 : a - 1 = beta := by rw [ea]; ring
    rw [e1, e2, em, ea] at h; linarith
  have S9 : x * (1 + beta) * (q + (beta - n + beta * r) / (1 + r + n) * sig)
      ≤ (y * (1 + r) - x * (n + t) - t) * l
        + (beta - n + beta * r) / (1 + r + n) * (x * (1 + beta - (n + t)) + y * (1 + r) - t) := by
    have Rn : 0 < 1 + r + n := by linarith
    have h := mul_le_mul_of_nonneg_right r7 Xs0.le
    have e1 : J * a * (q * (R + n) + ((a - 1) * R - n) * sig) * Xs = (J * Xs) * a * (q * (R + n) + ((a - 1) * R - n) * sig) := by ring
    have e2 : ((k - J * m) * (R + n) * l + ((a - 1) * R - n) * (J * (a - m) + k)) * Xs
        = (k * Xs - (J * Xs) * m) * (R + n) * l + ((a - 1) * R - n) * ((J * Xs) * (a - m) + k * Xs) := by ring
    have e3 : (a - 1) * R - n = beta - n + beta * r := by rw [ea, eR']; ring
    rw [e1, e2, JX, kX, e3, ea, em, eR'] at h
    refine le_of_mul_le_mul_right ?_ Rn
    have e4 : x * (1 + beta) * (q + (beta - n + beta * r) / (1 + r + n) * sig) * (1 + r + n)
        = x * (1 + beta) * (q * (1 + r + n) + (beta - n + beta * r) * sig) := by field_simp
    have e5 : ((y * (1 + r) - x * (n + t) - t) * l
          + (beta - n + beta * r) / (1 + r + n) * (x * (1 + beta - (n + t)) + y * (1 + r) - t)) * (1 + r + n)
        = (y * (1 + r) - t - x * (n + t)) * (1 + r + n) * l
          + (beta - n + beta * r) * (x * (1 + beta - (n + t)) + (y * (1 + r) - t)) := by field_simp; ring
    rw [e4, e5]; exact h
  rw [hJb] at S2 S3
  rw [hJb] at Jb0
  exact ⟨vn', l1, S1, S2, S3, S4, r6', S9, Jb0⟩

/-- The hypotheses of the main case on the shape. -/
def Main : Nums → Prop := fun ⟨a, b, m, i, d, f, J, c, k, H, s0, s1⟩ =>
    ((1 - b) * k + m * (1 - J - c) < 0 ∧ 1 - c - k + J * (m - b) < 0 ∧ b * s0 ≤ H + m ∧ b * (J + c + k - 1) < c * (a - 1 + b - m)) ∧ 0 < b * (1 - i) - d * (a - 1) ∧ J * m < k ∧ (1 - i) * (1 - c - k) < J * (f - d) ∧ 1 ≤ J + c ∧ 1 ≤ b ∧ J * d < c * (1 - i) ∧ 1 < c + k ∧
      (b - m - (1 - c - k) / J) * ((1 - J) * b / c) * ((a - 1) * ((k + c * s1) / (1 - J)) - (m - b * s1)) ≤
        max 1 ((1 - J) * b / c) * (a * (m - b * s1) * (a - 1 - (m - b * s1) - ((k + c * s1) / (1 - J) - 1)))

/-- The hypotheses of the main case do not give the sign of the first view. At this solid other theorems apply. -/
example : ∃ N : Nums, N.Label ∧ Main N ∧ ¬ FirstView N ∧ N.b * N.s0 < N.H + N.m :=
  ⟨⟨4, 27/10, 11/10, 3/7, 27/70, 51/70, 175/383, 216/383, 252/383, 283/415, 121/2241, 1/27⟩, by constructor <;> norm_num,
    by norm_num [Main], by norm_num [FirstView], by norm_num⟩

/-- The hypotheses of the main case allow `b s0 = H + m`, also with the first view. At this solid other theorems apply. -/
example : ∃ N : Nums, N.Label ∧ Main N ∧ FirstView N ∧ N.b * N.s0 = N.H + N.m :=
  ⟨⟨10, 99/20, 35/8, 283/1113, 2739/7420, 2407/1272, 5/16, 99/64, 205/128, -63/20, 49/198, 5/66⟩, by constructor <;> norm_num,
    by norm_num [Main], by norm_num [FirstView], by norm_num⟩

end MinimalityExtra.PentagonalBipyramid.OpenShape

/-!
## The main case: `b s0 = H + m`, and a first view without its signs

The criterion with two rows at a face view, the stopped wall theorem and the far view theorem hold also with `b s0 ≤ H + m`. Where the first view does not have
its signs, with `g > 0` and `y ≥ 1`, the two rows of that view follow from the other rows.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

set_option maxHeartbeats 1000000

namespace MinimalityExtra.PentagonalBipyramid.OpenShape

open MinimalityExtra MinimalityExtra.PentagonalBipyramid MinimalityExtra.PentagonalBipyramid.FiveRows
open MinimalityExtra.FiveWrongOrders (Loc)

/-- The row of the stopped wall where it is at the third vertex, `b s0 = H + m`: it is a row of the view at the rim. -/
theorem rim_row {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {a b m i d f J c k H s0 s1 R : ℝ} (W : StoppedWall.Ring x U V a b m i d f J c k)
    (hL : ¬ IsLocallyRupert (Finset.univ.image x)) (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k)
    (hR : (1 - i) * R = f - d * s1) (hA : J * H + c * s0 + k = 1) (hH : i * H - d * s0 + f = 1) (R1 : 1 < R) (ck : 1 < c + k)
    (n0 : b * s1 < m) (mb : m ≤ b) (z4 : (1 - b) * k + m * (1 - J - c) < 0) (w0 : b * s0 ≤ H + m)
    (front : b * (J + c + k - 1) ≤ c * (a - 1 + b - m)) :
    0 ≤ ⟪StoppedWall.wv x b (-m), x 0 - x 6⟫ := by
  obtain ⟨a0, b0, m0, k0, i0, di, L0, -⟩ := W.pos
  obtain ⟨G, hG⟩ : ∃ G, G * (b * f - d * m) = b * (1 - i) - d * (a - 1) := ⟨_, div_mul_cancel₀ _ L0.ne'⟩
  obtain ⟨N, hN⟩ : ∃ N, N * (i * b - d) = b * (1 - f) + d * (m - a) := ⟨_, div_mul_cancel₀ _ (sub_pos.2 di).ne'⟩
  obtain ⟨-, Vs, -⟩ := BipyramidOutlineRows.faces W es hR hH hA hG hN
  have h := (FlatOutlines.rowsAtTheClosedRim W hL Vs R1 ck n0 mb (by linarith) (by linarith) (by linarith)).2.2.2
  have e1 : StoppedWall.wv x b (-m) = -SweepThroughAFace.view x 1 (-b) m := by
    unfold StoppedWall.wv SweepThroughAFace.view; module
  have e2 : x 0 - x 6 = -SweepThroughAFace.view x (-J) (-c) (1 - k) := by
    have e : x 0 - x 6 = (x 0 - x 3) - (x 6 - x 3) := by abel
    rw [e, W.hA]; unfold SweepThroughAFace.view; module
  rw [e1, e2, inner_neg_neg]; exact h

/-- The six rows of the criterion in the letters of the shape (the translation to `FiveRows`,
without the structure `Shape`). -/
theorem rows_open {n y beta b x t p r : ℝ} (n0 : 0 < n) (y0 : 0 < y) (beta0 : 0 < beta) (t0 : 0 < t) (p0 : 0 < p)
    (b1 : 1 ≤ b) (x0 : 0 < x) (yb : y ≤ b) (H2 : t ≤ p * n) (Rpn : p * n < 1 + r) (H1' : x * (n + t) + t < y * (1 + r))
    {a m i d f J c k s1 R I ep lam kap de q l sig v X W : ℝ} (hx : x = b * J / c)
    (hy : y = b * (1 - J) / c) (ht : t = b * s1) (hr : r = R - 1) (hbeta : beta = a - 1)
    (hn : n = m - b * s1) (c0 : 0 < c) (i1 : i < 1) 
    (es : s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k) (hR : (1 - i) * R = f - d * s1)
    (hI : I * J = 1 - c - k) (hep : ep * b = c * (a - 1 - m) - b * (J + k - 1))
    (hlam : lam * b = J * b + c) (hkap : kap * b = k * b + m * c) (hde : de = b - m - I)
    (hW : de * kap * W = (a + de) * ep + (1 - lam) * (a * q - de * l) - a * (ep + kap) * sig)
    (l0 : 0 ≤ l) (v0 : 0 ≤ v) (vn : v < m - b * s1) (hX : X * (a - 1 + l) = (1 - l) * (m - b * s1 - v))
    (r1 : lam * q + (ep + kap - 1) * sig ≤ ep) (r2 : a - 1 + l ≤ (m - b * s1 - v) * (1 + W))
    (r4 : 1 ≤ b → (b * s1 + v) * (m * (a - 1 + l) - (b - 1) * (1 - l) * (m - b * s1 - v))
      ≤ a * (q + (a - 1) * sig - (a - 1 - m)) * (m - b * s1 - v))
    (r6 : b * s1 * m * (R - p * v - X) ≤ (R - b * s1) * (b * s1 + v) * ((1 + p * b) * X - (R + p * (b * s1)))) :
    v < n ∧ l < 1 ∧
    (1 + x) * q + (beta - x) * sig ≤ beta - n - y * r ∧
    (beta + l) * (n + y * (1 + r)) ≤ (n - v) *
      ((n + y * (1 + r)) + (beta - n - y * r) * (1 + (1 + beta) * x / ((1 + x) * (b - (n + t)) + (n - x + y * r)))
        + (y - 1) * ((1 + beta) * x / ((1 + x) * (b - (n + t)) + (n - x + y * r)) * q - l)
        - (1 + beta) * x / ((1 + x) * (b - (n + t)) + (n - x + y * r)) * (beta + y) * sig) ∧
    (1 + beta) * (n - v) * (beta - (n + t)) + (t + v) * ((n + t) * (beta + l) - (b - 1) * (1 - l) * (n - v))
      ≤ (1 + beta) * (n - v) * (q + beta * sig) ∧
    t * (n + t) * ((1 + r - p * v) * (beta + l) - (1 - l) * (n - v))
      ≤ (1 + r - t) * (t + v) * ((1 + p * b) * ((1 - l) * (n - v)) - (1 + r + p * t) * (beta + l)) ∧
    0 < (1 + x) * (b - (n + t)) + (n - x + y * r) := by
  have b0 : 0 < b := by linarith
  have eR : (1 - J) * R - k = c * s1 := by
    have h : (1 - i) * ((1 - J) * R - k - c * s1) = 0 := by linear_combination (1 - J) * hR - es
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (sub_pos.2 i1).ne')
  obtain ⟨Xs, hXs⟩ : ∃ Xs, Xs = x + y := ⟨_, rfl⟩
  have Xs0 : 0 < Xs := hXs ▸ add_pos x0 y0
  have cX : c * Xs = b := by rw [hXs, hx, hy]; field_simp; ring
  have JX : J * Xs = x := by
    have : (c * Xs) * J = c * x := by rw [cX, hx]; field_simp
    exact mul_left_cancel₀ c0.ne' (by linear_combination this)
  have eR' : R = 1 + r := by linarith
  have em : m = n + t := by linarith
  have ea : a = 1 + beta := by linarith
  have kX : k * Xs = y * (1 + r) - t := by
    have h1 : k = (1 - J) * (1 + r) - c * s1 := by rw [← eR']; linarith
    have h2 : (1 - J) * Xs = y := by rw [sub_mul, one_mul, JX, hXs]; ring
    have h3 : c * s1 * Xs = t := by rw [ht, ← cX]; ring
    rw [h1, ← h2, ← h3]; ring
  have epX : ep * Xs = beta - n - y * r := by
    refine mul_right_cancel₀ b0.ne' ?_
    have h : ep * Xs * b = (ep * b) * Xs := by ring
    have h2 : (c * (a - 1 - m) - b * (J + k - 1)) * Xs = (c * Xs) * (a - 1 - m) - b * (J * Xs + k * Xs - Xs) := by ring
    rw [h, hep, h2, cX, JX, kX, hXs, ea, em]; ring
  have lamX : lam * Xs = 1 + x := by
    refine mul_right_cancel₀ b0.ne' ?_
    have h : lam * Xs * b = (lam * b) * Xs := by ring
    have h2 : (J * b + c) * Xs = (J * Xs) * b + c * Xs := by ring
    rw [h, hlam, h2, JX, cX]; ring
  have kapX : kap * Xs = n + y * (1 + r) := by
    refine mul_right_cancel₀ b0.ne' ?_
    have h : kap * Xs * b = (kap * b) * Xs := by ring
    have h2 : (k * b + m * c) * Xs = (k * Xs) * b + m * (c * Xs) := by ring
    rw [h, hkap, h2, kX, cX, em]; ring
  have eB : b - m = b - (n + t) := by rw [em]
  obtain ⟨Jb, hJb⟩ : ∃ Jb, Jb = (1 + x) * (b - (n + t)) + (n - x + y * r) := ⟨_, rfl⟩
  have H0 : 0 < y * (1 + r) - x * (n + t) - t := by linarith
  have Jb0 : 0 < Jb := by
    have e : Jb = x * (b - 1) + (b - y) + (y * (1 + r) - x * (n + t) - t) := by rw [hJb]; ring
    have := mul_nonneg x0.le (sub_nonneg.2 b1)
    linarith
  have deX : de * x = Jb := by
    have h1 : I * x = Xs - b - (y * (1 + r) - t) := by
      have h : I * J * Xs = (1 - c - k) * Xs := by rw [hI]
      have h2 : I * J * Xs = I * (J * Xs) := by ring
      have h3 : (1 - c - k) * Xs = Xs - c * Xs - k * Xs := by ring
      rw [h2, JX, h3, cX, kX] at h; exact h
    rw [hde, sub_mul, h1, hJb, hXs, em]; ring
  have de0 : 0 < de := pos_of_mul_pos_left (deX.symm ▸ Jb0) x0.le
  have vn' : v < n := by rw [hn]; exact vn
  rw [← hn] at hX r2 r4
  have d0 : 0 < n - v := by linarith
  have tR : t < R := by
    have : p * n < 1 + r := Rpn
    rw [eR']; linarith
  have bl : 0 < beta + l := by linarith
  have hX' : X * (beta + l) = (1 - l) * (n - v) := by rw [← hX, ea]; ring
  have r6' : t * (n + t) * ((1 + r - p * v) * (beta + l) - (1 - l) * (n - v))
      ≤ (1 + r - t) * (t + v) * ((1 + p * b) * ((1 - l) * (n - v)) - (1 + r + p * t) * (beta + l)) := by
    have h := mul_le_mul_of_nonneg_right r6 bl.le
    rw [← ht] at h
    rw [← eR', ← em]
    have e1 : t * m * (R - p * v - X) * (beta + l) = t * m * ((R - p * v) * (beta + l) - X * (beta + l)) := by ring
    have e2 : (R - t) * (t + v) * ((1 + p * b) * X - (R + p * t)) * (beta + l)
        = (R - t) * (t + v) * ((1 + p * b) * (X * (beta + l)) - (R + p * t) * (beta + l)) := by ring
    rw [e1, e2, hX'] at h; exact h
  have l1 : l < 1 := by
    by_contra h
    have h1 : (1 - l) * (n - v) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h]) d0.le
    have pv : p * v < 1 + r := lt_of_le_of_lt (mul_le_mul_of_nonneg_left vn'.le p0.le) Rpn
    have m0 : 0 < n + t := by linarith
    have h2 : 0 < t * (n + t) * ((1 + r - p * v) * (beta + l) - (1 - l) * (n - v)) := by
      refine mul_pos (mul_pos t0 m0) ?_
      have := mul_pos (sub_pos.2 pv) bl
      linarith
    have h3 : (1 + p * b) * ((1 - l) * (n - v)) - (1 + r + p * t) * (beta + l) < 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos (add_nonneg one_pos.le (mul_pos p0 b0).le) h1
      have := mul_pos (show 0 < 1 + r + p * t by have := mul_pos p0 t0; linarith) bl
      linarith
    have h4 : (1 + r - t) * (t + v) * ((1 + p * b) * ((1 - l) * (n - v)) - (1 + r + p * t) * (beta + l)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by rw [← eR']; linarith) (by linarith)) h3
    linarith
  have S1 : (1 + x) * q + (beta - x) * sig ≤ beta - n - y * r := by
    have h := mul_le_mul_of_nonneg_right r1 Xs0.le
    have e : (lam * q + (ep + kap - 1) * sig) * Xs = (lam * Xs) * q + (ep * Xs + kap * Xs - Xs) * sig := by ring
    have e2 : beta - n - y * r + (n + y * (1 + r)) - Xs = beta - x := by rw [hXs]; ring
    rw [e, lamX, epX, kapX, e2] at h; exact h
  have S2 : (beta + l) * (n + y * (1 + r)) ≤ (n - v) *
      ((n + y * (1 + r)) + (beta - n - y * r) * (1 + (1 + beta) * x / Jb) + (y - 1) * ((1 + beta) * x / Jb * q - l)
        - (1 + beta) * x / Jb * (beta + y) * sig) := by
    have N0 : 0 < n + y * (1 + r) := add_pos n0 (mul_pos y0 (by linarith))
    have u : (1 + beta) * x / Jb = a / de := by
      rw [← deX, ea]; field_simp
    have hNW : (n + y * (1 + r)) * W = (beta - n - y * r) * (1 + a / de) + (y - 1) * (a / de * q - l) - a / de * (beta + y) * sig := by
      have h1 : (de * kap * W) * Xs = ((a + de) * ep + (1 - lam) * (a * q - de * l) - a * (ep + kap) * sig) * Xs := by rw [hW]
      have h2 : (de * kap * W) * Xs = de * ((kap * Xs) * W) := by ring
      have h3 : ((a + de) * ep + (1 - lam) * (a * q - de * l) - a * (ep + kap) * sig) * Xs
          = (a + de) * (ep * Xs) + (Xs - lam * Xs) * (a * q - de * l) - a * (ep * Xs + kap * Xs) * sig := by ring
      have e4 : Xs - (1 + x) = y - 1 := by rw [hXs]; ring
      have e5 : beta - n - y * r + (n + y * (1 + r)) = beta + y := by ring
      rw [h2, h3, kapX, epX, lamX, e4, e5] at h1
      refine mul_left_cancel₀ de0.ne' ?_
      rw [h1]; field_simp; ring
    have h := mul_le_mul_of_nonneg_right r2 N0.le
    have e1 : a - 1 + l = beta + l := by rw [ea]; ring
    have e2 : (n - v) * (1 + W) * (n + y * (1 + r)) = (n - v) * ((n + y * (1 + r)) + (n + y * (1 + r)) * W) := by ring
    rw [e1, e2, hNW] at h
    rw [u]; linarith
  have S4 : (1 + beta) * (n - v) * (beta - (n + t)) + (t + v) * ((n + t) * (beta + l) - (b - 1) * (1 - l) * (n - v))
      ≤ (1 + beta) * (n - v) * (q + beta * sig) := by
    have h := r4 b1
    rw [← ht] at h
    have e1 : a - 1 + l = beta + l := by rw [ea]; ring
    have e2 : a - 1 = beta := by rw [ea]; ring
    rw [e1, e2, em, ea] at h; linarith
  rw [hJb] at S2
  rw [hJb] at Jb0
  exact ⟨vn', l1, S1, S2, S4, r6', Jb0⟩

/-- A solid of the main case whose first view does not have its signs. -/
example : ∃ N : Nums, N.Label ∧ Main N ∧ ¬ FirstView N ∧ N.b * (1 - N.k) < N.c * N.m ∧ N.c ≤ N.b * (1 - N.J) :=
  ⟨⟨383/20, 72/25, 3/2, 2/5, 1/20, 11/10, 9/20, 6/5, 7/10, -14/67, 22/67, 74/299⟩, by constructor <;> norm_num,
    by norm_num [Main], by norm_num [FirstView], by norm_num, by norm_num⟩

end MinimalityExtra.PentagonalBipyramid.OpenShape
