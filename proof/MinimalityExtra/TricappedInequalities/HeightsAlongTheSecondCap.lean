module

public import MinimalityExtra.TricappedInequalities.CapRowsAtOneView

@[expose] public section

/-!
# The cap `5` below the cap `6` and the corner `1`, in the views from the hub to the cap `6`

Let `l`, `m`, `w` be the edges from the hub to the corners `1`, `2`, `3`, let the caps `5` and `6` be given, and let the solid be not locally Rupert.
We look along `u = l - s m + (r s + y) w` with `y ≥ 0`; at `y = 0` this is the direction from the hub to the cap `6`.

* `cap_five_lt_cap_six_at`: at `y = 0` the cap `5` is lower than the cap `6`, if `d₁ b₃₂ ≤ (1 + b₁₃ - d₁) b₃₁`.
* `cap_five_lt_cap_six`: at every `y ≥ 0` the same holds if `(p + q - 1) s / d₂ < (1 - s + s r) / d₁`.
* `cap_five_lt_one_at`: at `y = 0` the cap `5` is lower than the corner `1`.
* `cap_five_lt_one`: at every `y ≥ 0` the same holds if `(s (p + q) - p) (r + q - r q) ≤ q (1 - s + s r) / d₁`.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TricappedHeightsAlongTheSecondCap

open Minimality.TricappedRows Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.TricappedViews
  TricappedOrdersAtOneView TricappedCapRowsAtOneView

variable {x : Fin 7 → ℝ³} {L : Letters}

/-- `p - s < (1 - s + s r) / d₁`, if `d₁ b₃₂ ≤ (1 + b₁₃ - d₁) b₃₁`. -/
theorem gap_lt (S : Shape L) (h : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31) : L.p - L.s < L.c * L.dlt := by
  have T := S.ratios
  have lev := gap_of_level S h
  have r0 : 0 < L.r := T.h0.trans T.hr
  have k0 : 0 < L.k := div_pos S.pos.b32 S.pos.b31
  have tk : L.t < L.k * L.r := by rw [← T.hk]; exact mul_lt_mul_of_pos_left T.hr k0
  have rc : L.r ≤ L.c := by
    unfold Letters.c
    linarith [mul_nonneg (sub_nonneg.2 (T.sp.trans T.p1).le) (sub_nonneg.2 T.r1.le)]
  have a : L.r * L.k ≤ L.c * L.dlt :=
    mul_le_mul rc (by linarith [T.q1]) k0.le (r0.le.trans rc)
  linarith [T.p1, T.st]

/-- The difference of the heights of the caps `6` and `5`, as a combination of three rows. -/
theorem caps_identity (S : Shape L) (v : ℝ × ℝ × ℝ) :
    L.lam * L.dot L.uM v - L.mu * L.dot L.uL v =
      (L.lam + L.mu) * L.dot L.vn v + (L.p - L.s) * L.mu * L.dot vy v + (L.c * L.dlt - L.E * L.gee) * L.dot vw v := by
  rw [lam_eq S, mu_gee S]
  simp only [Letters.dot, Letters.uM, Letters.uL, Letters.vn, Letters.E, Letters.c, vw, vy]; ring

theorem dot_comm (u v : ℝ × ℝ × ℝ) : L.dot u v = L.dot v u := by simp only [Letters.dot]; ring

/-- **The cap `5` is lower than the cap `6`** in the direction from the hub to the cap `6`. -/
theorem cap_five_lt_cap_six_at (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x))
    (lev : L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31) : L.mu * L.dot L.uM L.uL < L.lam * L.dot L.uM L.uM := by
  have T := S.ratios
  have C := capRows M S hN
  have P := S.pos
  have δ0 := dlt_pos S
  have g0 : 0 < L.gee := div_pos T.s0 P.d2
  have gs : L.gee ≤ L.s := div_le_self T.s0.le S.d2
  have a0 : 0 < L.p - L.s := sub_pos.2 T.sp
  have gap := gap_lt S lev
  have c0 : 0 < L.c := pos_of_mul_pos_left (a0.trans gap) δ0.le
  have E0 : 0 < L.E := by unfold Letters.E; linarith [T.st, T.sp, T.tq]
  have MA : 0 ≤ L.dot L.vn L.uM := dot_comm (L := L) L.uM L.vn ▸ C.MA
  have Mw : 0 < L.dot vw L.uM := dot_comm (L := L) L.uM vw ▸ C.Mw
  have Mwm : 0 ≤ L.dot vy L.uM := dot_comm (L := L) L.uM vy ▸ C.Mwm.le
  rcases le_or_gt (L.s * L.E) (L.p - L.s) with small | big
  · have k : L.E * L.gee < L.c * L.dlt := by
      have h := mul_le_mul_of_nonneg_left gs E0.le
      linarith
    have e := caps_identity S L.uM
    rw [dot_comm L.uL] at e
    refine sub_pos.1 ?_
    rw [e]
    exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (add_nonneg P.lam.le P.mu.le) MA) (mul_nonneg (mul_nonneg a0.le P.mu.le) Mwm))
      (mul_pos (sub_pos.2 k) Mw)
  -- the other case uses the bound for the product of the two caps
  have Z : L.dot L.uM L.uM = L.dot L.uM L.vn + L.c * L.dot L.uM vw := by
    simp only [Letters.dot, Letters.uM, Letters.vn, Letters.c, vw]; ring
  have Cv : L.dot L.uM (1, 0, 0) ≤ L.dot L.uM vw := by
    have e : L.dot L.uM (-1, 0, 1) = L.dot L.uM vw - L.dot L.uM (1, 0, 0) := by simp only [Letters.dot, vw]; ring
    exact sub_nonneg.1 (e ▸ C.Mwl)
  rcases cap_product_le M S hN with k | k
  · have U : L.s * (L.q + L.p * L.r) * L.dot L.uM vw ≤ L.p * L.dot L.uM L.uM := by
      have e : L.p * L.dot L.uM L.uM - L.s * (L.q + L.p * L.r) * L.dot L.uM vw =
          (L.p - L.s) * L.dot L.uM (1, 0, 0) - L.s * L.dot L.uM L.uL := by
        simp only [Letters.dot, Letters.uM, Letters.uL, vw]; ring
      exact sub_nonneg.1 (e ▸ sub_nonneg.2 k)
    have main : L.mu * (L.p - L.s) * L.p < L.lam * (L.s * (L.s * (L.q + L.p * L.r))) := by
      have e : L.lam * (L.s * (L.s * (L.q + L.p * L.r))) - L.mu * (L.p - L.s) * L.p =
          L.p * (L.s * (L.c * L.dlt) - L.gee * (L.p - L.s)) + (L.lam * L.s + L.c * L.p) * (L.s * L.E - (L.p - L.s)) := by
        rw [lam_eq S, mu_gee S]; unfold Letters.E Letters.c; ring
      have h1 : L.gee * (L.p - L.s) < L.s * (L.c * L.dlt) := mul_lt_mul' gs gap a0.le T.s0
      have h2 : 0 ≤ (L.lam * L.s + L.c * L.p) * (L.s * L.E - (L.p - L.s)) :=
        mul_nonneg (add_nonneg (mul_nonneg P.lam.le T.s0.le) (mul_nonneg c0.le (T.s0.trans T.sp).le)) (sub_nonneg.2 big.le)
      have h3 := mul_pos (T.s0.trans T.sp) (sub_pos.2 h1)
      linarith
    have Zs : L.s * L.dot L.uM L.uL ≤ (L.p - L.s) * L.dot L.uM vw := k.trans (mul_le_mul_of_nonneg_left Cv a0.le)
    refine lt_of_mul_lt_mul_left ?_ (mul_pos (T.s0.trans T.sp) T.s0).le
    have h1 := mul_le_mul_of_nonneg_left Zs (mul_nonneg P.mu.le (T.s0.trans T.sp).le)
    have h2 := mul_le_mul_of_nonneg_left U (mul_nonneg P.lam.le T.s0.le)
    have h3 := mul_lt_mul_of_pos_right main C.Mw
    linear_combination h1 + h2 + h3
  · have D0 : 0 < L.p - L.s + L.s * L.dlt + L.p * L.gee := by
      linarith [mul_pos T.s0 δ0, mul_pos (T.s0.trans T.sp) g0]
    have main : L.mu * (L.p - L.s) < (L.p - L.s + L.s * L.dlt + L.p * L.gee) * L.c := by
      have cp : L.p - L.s < L.c * L.p := by
        have h : 0 < L.s * (1 - L.p + L.p * L.r) :=
          mul_pos T.s0 (add_pos (sub_pos.2 T.p1) (mul_pos (T.s0.trans T.sp) (T.h0.trans T.hr)))
        unfold Letters.c; linarith
      rw [mu_gee S]
      linarith [mul_lt_mul_of_pos_right cp g0, mul_pos (mul_pos c0 T.s0) δ0]
    have Zs : (L.p - L.s + L.s * L.dlt + L.p * L.gee) * L.dot L.uM L.uL ≤ (L.p - L.s) * L.lam * L.dot L.uM vw :=
      k.trans (mul_le_mul_of_nonneg_left Cv (mul_nonneg a0.le P.lam.le))
    have ZZ : L.c * L.dot L.uM vw ≤ L.dot L.uM L.uM := by rw [Z]; linarith [C.MA]
    refine lt_of_mul_lt_mul_left ?_ D0.le
    have h1 := mul_le_mul_of_nonneg_left Zs P.mu.le
    have h2 := mul_le_mul_of_nonneg_left ZZ (mul_nonneg D0.le P.lam.le)
    have h3 := mul_lt_mul_of_pos_right main (mul_pos P.lam C.Mw)
    linear_combination h1 + h2 + h3

/-- **The cap `5` is lower than the cap `6`** in all the views `l - s m + (r s + y) w` with `y ≥ 0`. -/
theorem cap_five_lt_cap_six (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) (h : L.E * L.gee < L.c * L.dlt) {y : ℝ}
    (y0 : 0 ≤ y) : L.mu * L.dot L.uL (TricappedOrdersAtOneView.view L y) < L.lam * L.dot L.uM (TricappedOrdersAtOneView.view L y) := by
  have C := capRows M S hN
  have P := S.pos
  have a0 : 0 < L.p - L.s := sub_pos.2 S.ratios.sp
  have e1 : L.dot L.vn (TricappedOrdersAtOneView.view L y) = L.dot L.uM L.vn + y * L.dot vw L.vn := by
    simp only [Letters.dot, TricappedOrdersAtOneView.view, Letters.uM, Letters.vn, vw]; ring
  have e2 : L.dot vy (TricappedOrdersAtOneView.view L y) = L.dot L.uM vy + y * L.dot vw vy := by
    simp only [Letters.dot, TricappedOrdersAtOneView.view, Letters.uM, vw, vy]; ring
  have e3 : L.dot vw (TricappedOrdersAtOneView.view L y) = L.dot L.uM vw + y * L.dot vw vw := by
    simp only [Letters.dot, TricappedOrdersAtOneView.view, Letters.uM, vw]; ring
  refine sub_pos.1 ?_
  rw [caps_identity S, e1, e2, e3]
  exact add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (add_nonneg P.lam.le P.mu.le) (add_nonneg C.MA (mul_nonneg y0 C.Aw)))
    (mul_nonneg (mul_nonneg a0.le P.mu.le) (add_nonneg C.Mwm.le (mul_nonneg y0 C.wwm.le))))
    (mul_pos (sub_pos.2 h) (add_pos_of_pos_of_nonneg C.Mw (mul_nonneg y0 C.ww.le)))

/-- **The cap `5` is lower than the corner `1`** in the direction from the hub to the cap `6`. -/
theorem cap_five_lt_one_at (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x)) :
    L.dot L.uM L.uL < L.lam * L.dot L.uM (1, 0, 0) := by
  have T := S.ratios
  have C := capRows M S hN
  have P := S.pos
  have δ0 := dlt_pos S
  have q0 : 0 < L.q := T.t0.trans T.tq
  have e : L.lam * L.dot L.uM (1, 0, 0) - L.dot L.uM L.uL =
      (1 + L.lam) * L.dot L.uM L.vn - (L.s * (1 + L.lam) - L.p) * L.dot L.uM vy + L.dlt * L.dot L.uM vw := by
    rw [lam_eq S]
    simp only [Letters.dot, Letters.uM, Letters.uL, Letters.vn, Letters.E, vw, vy]; ring
  have r3 : (L.s + L.q - 1) * L.dot L.uM vy ≤ L.dot L.uM L.vn := by
    have e : L.dot L.uM (1, -(1 - L.q), -L.q) = L.dot L.uM L.vn - (L.s + L.q - 1) * L.dot L.uM vy := by
      simp only [Letters.dot, Letters.vn, vy]; ring
    exact sub_nonneg.1 (e ▸ C.high)
  have Xv : L.dot L.uM vy ≤ L.dot L.uM vw := by
    have e : L.dot L.uM (0, 1, 0) = L.dot L.uM vw - L.dot L.uM vy := by simp only [Letters.dot, vw, vy]; ring
    exact sub_nonneg.1 (e ▸ C.Mm)
  have l1 : 0 < 1 + L.lam := by linarith [P.lam]
  have h := mul_le_mul_of_nonneg_left r3 l1.le
  have low : L.dlt * (L.dot L.uM vw - L.dot L.uM vy) + L.lam * L.q * L.dot L.uM vy ≤
      L.lam * L.dot L.uM (1, 0, 0) - L.dot L.uM L.uL := by
    have i : L.lam = L.p + L.q - 1 + L.dlt := by rw [lam_eq S]; rfl
    rw [e]
    linear_combination h + L.dot L.uM vy * i
  have pos : 0 < L.dlt * (L.dot L.uM vw - L.dot L.uM vy) + L.lam * L.q * L.dot L.uM vy := by
    refine add_pos_of_nonneg_of_pos (mul_nonneg δ0.le (sub_nonneg.2 Xv)) (mul_pos (mul_pos P.lam q0) C.Mwm)
  exact sub_pos.1 (pos.trans_le low)

/-- **The cap `5` is lower than the corner `1`** in all the views `l - s m + (r s + y) w` with `y ≥ 0`. -/
theorem cap_five_lt_one (M : Model x L) (S : Shape L) (hN : ¬ IsLocallyRupert (univ.image x))
    (h : (L.s * (L.p + L.q) - L.p) * (L.r + L.q - L.r * L.q) ≤ L.q * (L.c * L.dlt)) {y : ℝ} (y0 : 0 ≤ y) :
    L.dot L.uL (TricappedOrdersAtOneView.view L y) < L.lam * L.dot (1, 0, 0) (TricappedOrdersAtOneView.view L y) := by
  have T := S.ratios
  have C := capRows M S hN
  have P := S.pos
  have δ0 := dlt_pos S
  have q0 : 0 < L.q := T.t0.trans T.tq
  have r0 : 0 < L.r := T.h0.trans T.hr
  have J0 : 0 < L.r * L.s + L.q := add_pos (mul_pos r0 T.s0) q0
  have c0 : 0 < L.c := by unfold Letters.c; linarith [mul_pos T.s0 r0, T.sp, T.p1]
  have at0 := cap_five_lt_one_at M S hN
  have W : 0 ≤ L.lam * L.dot vw (1, 0, 0) - L.dot vw L.uL := by
    rcases le_or_gt (L.s * (1 + L.lam) - L.p) 0 with th | th
    · have e : L.lam * L.dot vw (1, 0, 0) - L.dot vw L.uL =
          (1 + L.lam) * L.dot vw L.vn - (L.s * (1 + L.lam) - L.p) * L.dot vw vy + L.dlt * L.dot vw vw := by
        rw [lam_eq S]
        simp only [Letters.dot, Letters.uL, Letters.vn, Letters.E, vw, vy]; ring
      rw [e]
      have h1 := mul_nonneg (show 0 ≤ 1 + L.lam by linarith [P.lam]) C.Aw
      have h2 := mul_nonpos_of_nonpos_of_nonneg th C.wwm.le
      have h3 := mul_nonneg δ0.le C.ww.le
      linarith
    · have K := corner_row M S hN
      have e : L.c * (L.r * L.s + L.q) * (L.lam * L.dot vw (1, 0, 0) - L.dot vw L.uL) =
          (L.r * L.s + L.q) * (L.q + L.p * L.r) * L.dot vw L.vn + L.c * (L.s * (1 + L.lam) - L.p) * L.dot vw (ridge L) +
            (L.q * (L.c * L.dlt) - (L.s * (L.p + L.q) - L.p) * (L.r + L.q - L.r * L.q)) * L.dot vw L.uM := by
        rw [lam_eq S]
        simp only [Letters.dot, Letters.uL, Letters.uM, Letters.vn, Letters.E, Letters.c, ridge, vw]; ring
      have Mw : 0 ≤ L.dot vw L.uM := dot_comm (L := L) L.uM vw ▸ C.Mw.le
      refine nonneg_of_mul_nonneg_right (a := L.c * (L.r * L.s + L.q)) ?_ (mul_pos c0 J0)
      rw [e]
      exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg J0.le (add_pos q0 (mul_pos (T.s0.trans T.sp) r0)).le) C.Aw)
        (mul_nonneg (mul_nonneg c0.le th.le) K)) (mul_nonneg (sub_nonneg.2 h) Mw)
  have e : L.lam * L.dot (1, 0, 0) (TricappedOrdersAtOneView.view L y) - L.dot L.uL (TricappedOrdersAtOneView.view L y) =
      (L.lam * L.dot L.uM (1, 0, 0) - L.dot L.uM L.uL) + y * (L.lam * L.dot vw (1, 0, 0) - L.dot vw L.uL) := by
    simp only [Letters.dot, TricappedOrdersAtOneView.view, Letters.uM, vw]; ring
  refine sub_pos.1 ?_
  rw [e]
  exact add_pos_of_pos_of_nonneg (sub_pos.2 at0) (mul_nonneg y0 W)

/-- The conditions on the numbers can be satisfied. -/
example : let L : Letters := ⟨11 / 10, 77 / 100, 209 / 200, 2, 4, 8 / 5, 2, 10 / 3, 8 / 3, 1, 1, 1, 0, 0, 0⟩
    Shape L ∧ L.d1 * L.b32 ≤ (1 + L.b13 - L.d1) * L.b31 ∧ L.E * L.gee < L.c * L.dlt ∧
      (L.s * (L.p + L.q) - L.p) * (L.r + L.q - L.r * L.q) ≤ L.q * (L.c * L.dlt) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [Letters.D1, Letters.D2, Letters.D3, Letters.E, Letters.gee, Letters.c, Letters.dlt, Letters.p, Letters.q, Letters.r,
      Letters.s]

end MinimalityExtra.TricappedHeightsAlongTheSecondCap
