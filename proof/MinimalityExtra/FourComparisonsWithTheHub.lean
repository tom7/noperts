module

public import MinimalityExtra.RowOfTheFaceView
public import MinimalityExtra.RowOfTheLevel
public import MinimalityExtra.ComparisonsWithTheHub

@[expose] public section

/-!
# From the eleven comparisons to "locally Rupert"

The notation is that of `Shape` and `Rows` in `MinimalityExtra.NineInequalities`. Seven of the eleven comparisons of `Ten` and `upperD _ _ _ _ 5`
are true for every solid that is not locally Rupert. The remaining four compare the hub with the upper bounds; they are `HubRows`.

* `ten_of_hubRows`: the eleven comparisons from `Shape`, `Rows` and `HubRows`.
* `isLocallyRupert_of_four`: a solid is locally Rupert, if `HubRows` follows from the inequalities of the solid.
* `isLocallyRupert_of_high_t`: the case `5 b₁₃ ≤ d₁`.
-/

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewsAlongAHubFace Minimality.FourViews Minimality.OneCloseOuterFace
open Minimality.LinearMotionInACell (upperCm upperD slopeB slopeC slopeD slopeE)

namespace Minimality.NineInequalities

/-- **The four comparisons with the hub**, in the products divided by `⟪m, w⟫`. `H` is the hub and `E` the fourth slope. -/
structure HubRows (al be e b v κ n h ll lm lw mm Ll Lm Lw Ml Mm Mw : ℝ) : Prop where
  Cm :
    let θ := cmθ (63 / 20) al e b v
    let c₂ := cmc (7 / 5) b v
    let μ := cmμ b n
    let E := (1 - al) / (be - b * v + b * v / 2)
    let fm := b * v / 2 * mm + 1 - lm
    let fM := (b * v / 2 * Mm + Mw - Ml) / n
    let H := Mm / n + c₂ * fM + μ * (θ * fM - Mw / n)
    H < (E - μ) * cmSlope θ c₂ μ (cmC b v) mm fm fM (Mm / n) (Mw / n)
  Dm :
    let θ := cmθ (63 / 20) al e b v
    let c₂ := cmc (7 / 5) b v
    let μ := cmμ b n
    let D := (1 - al) / (e - 1 + al + b * v / 2)
    let E := (1 - al) / (be - b * v + b * v / 2)
    let fm := b * v / 2 * mm + 1 - lm
    let fM := (b * v / 2 * Mm + Mw - Ml) / n
    let H := Mm / n + c₂ * fM + μ * (θ * fM - Mw / n)
    H < (E - μ) * (((mm + c₂ * fm) - D * (θ * fm - 1) - H) / (D + μ))
  DL :
    let θ := cmθ (63 / 20) al e b v
    let c₂ := cmc (7 / 5) b v
    let μ := cmμ b n
    let D := (1 - al) / (e - 1 + al + b * v / 2)
    let E := (1 - al) / (be - b * v + b * v / 2)
    let fM := (b * v / 2 * Mm + Mw - Ml) / n
    let fL := (b * v / 2 * Lm + Lw - Ll) / h
    let H := Mm / n + c₂ * fM + μ * (θ * fM - Mw / n)
    H < (E - μ) * (((Lm / h + c₂ * fL) - D * (θ * fL - Lw / h) - H) / (D + μ))
  Xl :
    let θ := cmθ (63 / 20) al e b v
    let c₂ := cmc (7 / 5) b v
    let μ := cmμ b n
    let E := (1 - al) / (be - b * v + b * v / 2)
    let fM := (b * v / 2 * Mm + Mw - Ml) / n
    let fl := b * v / 2 * lm + lw - ll
    let H := Mm / n + c₂ * fM + μ * (θ * fM - Mw / n)
    H < (E - μ) * (lw - θ * fl)

variable {al be e b v κ z y n h ll lm lw mm ww Ll Lm Lw Ml Mm Mw : ℝ}

/-- **The eleven comparisons** for velocities `X`, `Y` that are `N` times the scaled ones. -/
theorem ten_of_hubRows (S : Shape al be e b v κ z) (R : Rows al be e b v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw) (e1 : e ≤ 1)
    (row12 : lw ≤ b * v * 1 + z * ww)
    (row13 : (Mw - Ml) + be * Mm ≤ (b * v + (e - 1 + al))
      * (κ / (b * v) * (ww - lw) - (Lm - (al + κ)) + κ / (b * v) * (1 - b * v) - (1 + κ / (b * v)) * (1 - be)))
    (NL : (ww - lw) * (κ + (1 - b * v) * mm - Mm) ≤ (lw - 1) * (lm - 1))
    (H : HubRows al be e b v κ n h ll lm lw mm Ll Lm Lw Ml Mm Mw)
    {N θ c : ℝ} (N0 : 0 < N) (hθ : θ = cmθ (63 / 20) al e b v) (hc : c = cmc (7 / 5) b v) {X Y : Fin 7 → ℝ}
    (X1 : X 1 = N * (θ * (b * v / 2 * lm + lw - ll) - lw))
    (X2 : X 2 = N * (θ * (b * v / 2 * mm + 1 - lm) - 1))
    (X5 : X 5 = N * (θ * ((b * v / 2 * Lm + Lw - Ll) / h) - Lw / h))
    (X6 : X 6 = N * (θ * ((b * v / 2 * Mm + Mw - Ml) / n) - Mw / n))
    (Y2 : Y 2 = N * (mm + c * (b * v / 2 * mm + 1 - lm)))
    (Y5 : Y 5 = N * (Lm / h + c * ((b * v / 2 * Lm + Lw - Ll) / h)))
    (Y6 : Y 6 = N * (Mm / n + c * ((b * v / 2 * Mm + Mw - Ml) / n))) :
    Ten (-cmμ b n) (cmC b v) ((1 - al) / (e - 1 + al + b * v / 2)) ((1 - al) / (be - b * v / 2)) X Y
      ∧ 0 < upperD (-cmμ b n) ((1 - al) / (e - 1 + al + b * v / 2)) X Y 5 := by
  have two : κ / (b * v) ≤ 1 / 2 ∧ e ≤ 1 ∨ 1 / 2 < κ / (b * v) ∧ (ww - lw) * (κ + (1 - b * v) * mm - Mm) ≤ (lw - 1) * (lm - 1) :=
    (le_or_gt (κ / (b * v)) (1 / 2)).imp (fun k => ⟨k, e1⟩) (fun k => ⟨k, NL⟩)
  have cg := cm_gaps S R (a1 := 63 / 20) (a2 := 7 / 5) le_rfl le_rfl two
  have am := am_comparisons S R (a1 := 63 / 20) (a2 := 7 / 5) (by norm_num)
  have dl := xl_dl_rows S R e1
  have dm := xl_dm_rows S R e1 row13
  have xl := xl_xl_rows S R e1 row13 NL (a1 := 63 / 20) le_rfl
  have h1 := H.Cm
  have h2 := H.Dm
  have h3 := H.DL
  have h4 := H.Xl
  simp only [← hθ, ← hc] at cg am dl dm xl h1 h2 h3 h4
  obtain ⟨C0, c1, c2⟩ := cg
  obtain ⟨am5, am2⟩ := am
  replace am2 := am2 e1 row12
  have eE : be - b * v + b * v / 2 = be - b * v / 2 := by ring
  rw [eE] at h1 h2 h3 h4
  have u0 := S.u0
  have n0 : 0 < n := by rw [R.en]; linarith [S.ube, S.be1, S.κ0, S.v0]
  have μ0 : 0 ≤ cmμ b n := by
    have : 1 / b ≤ 1 := (div_le_one S.b0).2 S.b1
    exact div_nonneg (mul_nonneg zero_le_two (by linarith)) (by linarith)
  have D0 : 0 < (1 - al) / (e - 1 + al + b * v / 2) := div_pos (sub_pos.2 S.al1) (by linarith [S.s0])
  generalize cmμ b n = μ at *
  generalize cmC b v = C at *
  generalize (1 - al) / (e - 1 + al + b * v / 2) = D at *
  generalize (1 - al) / (be - b * v / 2) = E at *
  generalize b * v / 2 * lm + lw - ll = fl at *
  generalize b * v / 2 * mm + 1 - lm = fm at *
  generalize (b * v / 2 * Lm + Lw - Ll) / h = fL at *
  generalize (b * v / 2 * Mm + Mw - Ml) / n = fM at *
  generalize Lm / h = P at *
  generalize Lw / h = Q at *
  generalize Mm / n = U at *
  generalize Mw / n = W at *
  have Dμ : 0 < D + μ := by linarith
  have CM : upperCm (-μ) C X Y = N * ((U + c * fM + μ * (θ * fM - W) - (mm + c * fm) - C * (θ * fm - 1) + (C - μ) * (θ * fM - W)) / (C - μ)) := by
    have C0' : -μ + C ≠ 0 := by rw [neg_add_eq_sub]; exact C0.ne'
    have := C0.ne'
    rw [upperCm, X2, X6, Y2, Y6]; field_simp; ring
  have CM' : upperCm (-μ) C X Y = N * (cmSlope θ c μ C mm fm fM U W + (θ * fM - W)) := by
    rw [CM, cmSlope]
    have := C0.ne'
    field_simp
  have DM : upperD (-μ) D X Y 2 = N * ((θ * fM - W) + ((mm + c * fm) - D * (θ * fm - 1) - (U + c * fM + μ * (θ * fM - W))) / (D + μ)) := by
    have := Dμ.ne'
    rw [upperD, sub_neg_eq_add, X2, X6, Y2, Y6]; field_simp; ring
  have DL : upperD (-μ) D X Y 5 = N * ((θ * fM - W) + ((P + c * fL) - D * (θ * fL - Q) - (U + c * fM + μ * (θ * fM - W))) / (D + μ)) := by
    have := Dμ.ne'
    rw [upperD, sub_neg_eq_add, X5, X6, Y5, Y6]; field_simp; ring
  have mulN : ∀ {p q : ℝ}, p < q → N * p < N * q := fun k => mul_lt_mul_of_pos_left k N0
  have pos : ∀ {p : ℝ}, 0 < p → 0 < N * p := fun k => mul_pos N0 k
  have addD : ∀ {a Z H : ℝ}, H + (D + μ) * a < Z + (D + μ) * 0 → 0 < -a + (Z - H) / (D + μ) := fun {a Z H} k => by
    have : a < (Z - H) / (D + μ) := by rw [lt_div_iff₀ Dμ]; linarith
    linarith
  have dpos : ∀ {Z H a : ℝ}, H - (D + μ) * a < Z → 0 < a + (Z - H) / (D + μ) := fun {Z H a} k => by
    have : -a < (Z - H) / (D + μ) := by rw [lt_div_iff₀ Dμ]; linarith
    linarith
  have dlt : ∀ {Z H a p : ℝ}, H - (D + μ) * p < Z → a - p < a + (Z - H) / (D + μ) := fun {Z H a p} k => by
    have : -p < (Z - H) / (D + μ) := by rw [lt_div_iff₀ Dμ]; linarith
    linarith
  have eh : ∀ {up : ℝ}, U + c * fM + μ * (θ * fM - W) < (E - μ) * up →
      N * (U + c * fM) + E * (N * (θ * fM - W)) < (-μ + E) * (N * ((θ * fM - W) + up)) := fun {up} k => by
    have := mulN k
    linear_combination this
  have U5 : 0 < upperD (-μ) D X Y 5 := by rw [DL]; exact pos (dpos (by linarith))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, U5⟩
  · rw [CM]; exact pos (div_pos (by linarith) C0)
  · rw [DM]; exact pos (dpos (by linarith))
  · rw [CM', X6, X5, ← mul_sub]; refine mulN ?_
    have : 0 < cmSlope θ c μ C mm fm fM U W + (θ * fL - Q) := by
      have e : cmSlope θ c μ C mm fm fM U W + (θ * fL - Q)
          = (U + c * fM + μ * (θ * fM - W) - (mm + c * fm) - C * (θ * fm - 1) + (C - μ) * (θ * fL - Q)) / (C - μ) := by
        rw [cmSlope]; have := C0.ne'; field_simp
      rw [e]; exact div_pos c2 C0
    linarith
  · rw [DM, X6, X5, ← mul_sub]; exact mulN (dlt (by linarith))
  · rw [DL, X6, X5, ← mul_sub]; exact mulN (dlt (by linarith))
  · rw [X6, X5, X1, ← mul_sub, ← mul_sub]; exact mulN (by linarith)
  · rw [CM', X6, Y6, add_comm (cmSlope θ c μ C mm fm fM U W)]; exact eh h1
  · rw [DM, X6, Y6]; exact eh h2
  · rw [DL, X6, Y6]; exact eh h3
  · rw [X6, Y6, X1, ← mul_sub]
    have := eh h4
    convert this using 3
    ring

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b' : Fin 7 → Fin 7 → ℝ} {e' f g : ℝ³}

/-- **The seven other comparisons are proved.** A solid is locally Rupert, if the four comparisons with the hub follow from the inequalities
for a solid that is not locally Rupert. -/
theorem isLocallyRupert_of_four (hS : Solid x) (F : Frame x d b' e' f g) (h12 : b' 1 2 ≤ d 1) (h23 : b' 2 3 ≤ d 2) (h3 : Close d b') (hd : d 3 < 1 ∨ 1 ≤ d 1)
    (ne : b' 1 3 < d 1 ∨ 1 < d 2)
    (hub : ∀ y n h ll lm lw mm ww Ll Lm Lw Ml Mm Mw : ℝ,
      let al := b' 1 3 / d 1
      let be := b' 1 2 / d 1
      let e := 1 / d 1
      let v := 1 / b' 2 1
      let κ := b' 2 3 / b' 2 1
      let z := d 3 / b' 3 1
      ¬ IsLocallyRupert (univ.image x) → Shape al be e (d 2) v κ z → e ≤ 1 → Rows al be e (d 2) v κ z y n h ll lm lw mm 1 ww Ll Lm Lw Ml Mm Mw →
        lw ≤ d 2 * v * 1 + z * ww →
        (Mw - Ml) + be * Mm ≤ (d 2 * v + (e - 1 + al))
          * (κ / (d 2 * v) * (ww - lw) - (Lm - (al + κ)) + κ / (d 2 * v) * (1 - d 2 * v) - (1 + κ / (d 2 * v)) * (1 - be)) →
        (ww - lw) * (κ + (1 - d 2 * v) * mm - Mm) ≤ (lw - 1) * (lm - 1) →
        HubRows al be e (d 2) v κ n h ll lm lw mm Ll Lm Lw Ml Mm Mw) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  have e1 := inv_le hS F hN h12 h23 hd
  have N0 : 0 < ⟪x 2 - x 0, x 3 - x 0⟫ := (prods hS F hN (ranked hS F hN h12 h23 h3 ne)).N0
  obtain ⟨y, S, R, row12, row13⟩ := rows_all_of hS F hN h12 h23 h3 ne
  have NL := nl_of hS F hN h12 h23 h3 ne
  dsimp only at NL
  have H := hub _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN S e1 R row12 row13 NL
  have b21 := F.T.cj.b0
  have d2 := F.T.cj.d0
  have n0 : 0 < D d b' 2 1 3 / b' 2 1 := div_pos F.T.cj.D0 b21
  have h0 : 0 < D d b' 1 2 3 / d 1 := div_pos F.T.ci.D0 F.T.ci.d0
  have u0 := S.u0
  have u1 : d 2 * (1 / b' 2 1) < 1 := S.ube.trans_le S.be1
  obtain ⟨y0, hy⟩ : ∃ y0, y0 = d 2 / (2 * b' 2 1) := ⟨_, rfl⟩
  have ey : y0 = d 2 * (1 / b' 2 1) / 2 := by rw [hy]; field_simp
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = cmθ (63 / 20) (b' 1 3 / d 1) (1 / d 1) (d 2) (1 / b' 2 1) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by
    rw [hθ, cmθ]
    have := S.s0
    exact div_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (mul_pos (sub_pos.2 S.al1) (by linarith))
  obtain ⟨η, hη⟩ : ∃ η, η = 14 / 5 * (1 - d 2 * (1 / b' 2 1)) / (d 2 * (1 / b' 2 1)) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; exact div_pos (mul_pos (by norm_num) (by linarith)) u0
  have hc : 2 * b' 2 1 / d 2 + η = cmc (7 / 5) (d 2) (1 / b' 2 1) := by
    rw [hη, cmc]; field_simp; ring
  have eB : slopeB d b' y0 1 = -cmμ (d 2) (D d b' 2 1 3 / b' 2 1) := by
    have den : d 2 + (1 + b' 2 3 - d 2) * y0 = d 2 * (1 + D d b' 2 1 3 / b' 2 1) / 2 := by rw [hy, D]; field_simp; ring
    have := d2.ne'
    have : 1 + D d b' 2 1 3 / b' 2 1 ≠ 0 := by linarith
    rw [slopeB, den, cmμ]; field_simp; ring
  have eC : slopeC y0 1 = cmC (d 2) (1 / b' 2 1) := by rw [slopeC, cmC, ey]
  have eD : slopeD d b' y0 1 = (1 - b' 1 3 / d 1) / (1 / d 1 - 1 + b' 1 3 / d 1 + d 2 * (1 / b' 2 1) / 2) := by
    have := F.T.ci.d0.ne'
    have e2 : 1 / d 1 - 1 + b' 1 3 / d 1 + d 2 * (1 / b' 2 1) / 2 = (1 + b' 1 3 - d 1 + d 1 * y0) / d 1 := by rw [ey]; field_simp; ring
    have e3 : 1 - b' 1 3 / d 1 = (d 1 - b' 1 3) / d 1 := by field_simp
    rw [slopeD, e2, e3, div_div_div_cancel_right₀ this, mul_one]
  have eE : slopeE d b' y0 1 = (1 - b' 1 3 / d 1) / (b' 1 2 / d 1 - d 2 * (1 / b' 2 1) / 2) := by
    have := F.T.ci.d0.ne'
    have e2 : b' 1 2 / d 1 - d 2 * (1 / b' 2 1) / 2 = (b' 1 2 - d 1 * y0) / d 1 := by rw [ey]; field_simp
    have e3 : 1 - b' 1 3 / d 1 = (d 1 - b' 1 3) / d 1 := by field_simp
    rw [slopeE, e2, e3, div_div_div_cancel_right₀ this, mul_one]
  have N1 := N0.ne'
  have n1 := n0.ne'
  have h1 := h0.ne'
  -- the products with the vector of the motion
  have rp : ∀ p : ℝ³, ⟪y0 • (x 2 - x 0) + (x 3 - x 0) - (x 1 - x 0), p⟫ = d 2 * (1 / b' 2 1) / 2 * ⟪x 2 - x 0, p⟫ + ⟪x 3 - x 0, p⟫ - ⟪x 1 - x 0, p⟫ :=
    fun p => by rw [inner_ray', ey]
  have c12 := real_inner_comm (x 1 - x 0) (x 2 - x 0)
  have c13 := real_inner_comm (x 1 - x 0) (x 3 - x 0)
  have c23 := real_inner_comm (x 2 - x 0) (x 3 - x 0)
  have X1 : mX x y0 θ 1 = ⟪x 2 - x 0, x 3 - x 0⟫ * (θ * (d 2 * (1 / b' 2 1) / 2 * (⟪x 1 - x 0, x 2 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) + ⟪x 1 - x 0, x 3 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫ - ⟪x 1 - x 0, x 1 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) - ⟪x 1 - x 0, x 3 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) := by
    rw [mX, rp, c12, c13]; field_simp
  have X2 : mX x y0 θ 2 = ⟪x 2 - x 0, x 3 - x 0⟫ * (θ * (d 2 * (1 / b' 2 1) / 2 * (⟪x 2 - x 0, x 2 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) + 1 - ⟪x 1 - x 0, x 2 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) - 1) := by
    rw [mX, rp, c23]; field_simp
  have X5 : mX x y0 θ 5 = ⟪x 2 - x 0, x 3 - x 0⟫ * (θ * ((d 2 * (1 / b' 2 1) / 2 * (D d b' 1 2 3 / d 1 * ⟪x 2 - x 0, x 5 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) + D d b' 1 2 3 / d 1 * ⟪x 3 - x 0, x 5 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫ - D d b' 1 2 3 / d 1 * ⟪x 1 - x 0, x 5 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) / (D d b' 1 2 3 / d 1)) - (D d b' 1 2 3 / d 1 * ⟪x 3 - x 0, x 5 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) / (D d b' 1 2 3 / d 1)) := by
    rw [mX, rp]
    generalize D d b' 1 2 3 / d 1 = hh at *
    field_simp
  have X6 : mX x y0 θ 6 = ⟪x 2 - x 0, x 3 - x 0⟫ * (θ * ((d 2 * (1 / b' 2 1) / 2 * (D d b' 2 1 3 / b' 2 1 * ⟪x 2 - x 0, x 6 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) + D d b' 2 1 3 / b' 2 1 * ⟪x 3 - x 0, x 6 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫ - D d b' 2 1 3 / b' 2 1 * ⟪x 1 - x 0, x 6 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) / (D d b' 2 1 3 / b' 2 1)) - (D d b' 2 1 3 / b' 2 1 * ⟪x 3 - x 0, x 6 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) / (D d b' 2 1 3 / b' 2 1)) := by
    rw [mX, rp]
    generalize D d b' 2 1 3 / b' 2 1 = nn at *
    field_simp
  have Y2 : mY x y0 (2 * b' 2 1 / d 2 + η) 2 = ⟪x 2 - x 0, x 3 - x 0⟫ * (⟪x 2 - x 0, x 2 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫ + cmc (7 / 5) (d 2) (1 / b' 2 1) * (d 2 * (1 / b' 2 1) / 2 * (⟪x 2 - x 0, x 2 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) + 1 - ⟪x 1 - x 0, x 2 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫)) := by
    rw [mY, hc, rp, c23]; field_simp
  have Y5 : mY x y0 (2 * b' 2 1 / d 2 + η) 5 = ⟪x 2 - x 0, x 3 - x 0⟫ * ((D d b' 1 2 3 / d 1 * ⟪x 2 - x 0, x 5 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) / (D d b' 1 2 3 / d 1) + cmc (7 / 5) (d 2) (1 / b' 2 1) * ((d 2 * (1 / b' 2 1) / 2 * (D d b' 1 2 3 / d 1 * ⟪x 2 - x 0, x 5 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) + D d b' 1 2 3 / d 1 * ⟪x 3 - x 0, x 5 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫ - D d b' 1 2 3 / d 1 * ⟪x 1 - x 0, x 5 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) / (D d b' 1 2 3 / d 1))) := by
    rw [mY, hc, rp]
    generalize D d b' 1 2 3 / d 1 = hh at *
    field_simp
  have Y6 : mY x y0 (2 * b' 2 1 / d 2 + η) 6 = ⟪x 2 - x 0, x 3 - x 0⟫ * ((D d b' 2 1 3 / b' 2 1 * ⟪x 2 - x 0, x 6 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) / (D d b' 2 1 3 / b' 2 1) + cmc (7 / 5) (d 2) (1 / b' 2 1) * ((d 2 * (1 / b' 2 1) / 2 * (D d b' 2 1 3 / b' 2 1 * ⟪x 2 - x 0, x 6 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) + D d b' 2 1 3 / b' 2 1 * ⟪x 3 - x 0, x 6 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫ - D d b' 2 1 3 / b' 2 1 * ⟪x 1 - x 0, x 6 - x 0⟫ / ⟪x 2 - x 0, x 3 - x 0⟫) / (D d b' 2 1 3 / b' 2 1))) := by
    rw [mY, hc, rp]
    generalize D d b' 2 1 3 / b' 2 1 = nn at *
    field_simp
  obtain ⟨T, U5⟩ := ten_of_hubRows S R e1 row12 row13 NL H N0 hθ rfl (X := mX x y0 θ) (Y := mY x y0 (2 * b' 2 1 / d 2 + η)) X1 X2 X5 X6 Y2 Y5 Y6
  rw [← eB, ← eC, ← eD, ← eE] at T
  rw [← eB, ← eD] at U5
  obtain ⟨-, -, k⟩ := always hS F hN h12 h23 h3 ne hy θ0 η0.le
  obtain ⟨k1, k2⟩ := k (Or.inl η0)
  exact hN (isLocallyRupert_of_thirteen hS F h12 h23 h3 ne hy θ0 η0.le T U5 k1 k2)

/-- **The case `t = 1 - b₁₃ / d₁ ≥ 4/5`.** -/
theorem isLocallyRupert_of_high_t (hS : Solid x) (F : Frame x d b' e' f g) (h12 : b' 1 2 ≤ d 1) (h23 : b' 2 3 ≤ d 2) (h3 : Close d b') (hd : d 3 < 1 ∨ 1 ≤ d 1)
    (t4 : 5 * b' 1 3 ≤ d 1) : IsLocallyRupert (univ.image x) := by
  have d1 := F.T.ci.d0
  refine isLocallyRupert_of_four hS F h12 h23 h3 hd (Or.inl (by linarith [F.T.ci.b1])) ?_
  intro y n h ll lm lw mm ww Ll Lm Lw Ml Mm Mw al be e v κ z _ S e1 R _ row13 _
  have t : 4 / 5 ≤ 1 - al := by
    have : al ≤ 1 / 5 := (div_le_iff₀ d1).2 (by linarith)
    linarith
  obtain ⟨k1, k2, k3, k4⟩ := eh_high_t S R e1 t row13
  exact ⟨k1, k2, k3, k4⟩

end Minimality.NineInequalities
