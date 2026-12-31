module

public import MinimalityExtra.TricappedCapDirectionRows
public import MinimalityExtra.LinearMotion
public import MinimalityExtra.PathInTheBasePlane
public import MinimalityExtra.NextToAHubEdge
public import MinimalityExtra.LeverPentagon
public import MinimalityExtra.PlaneView
public import MinimalityExtra.TricappedTieOfTwoFacesClosed
public import MinimalityExtra.FaceParallelToABaseEdge
public import MinimalityExtra.TricappedBaseLevelViewsAlgebra

/-!
# Views in which two corners of the base have one height

Proof of `TricappedWithSmallFirstNumberAndLargeThirdNumberIsLocallyRupert`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.TricappedRows

namespace MinimalityExtra.TricappedBaseLevel

/-- The quadrilateral views of the numbering `3 1 2` at the limit direction `l - u m - w' w`: the hub and the corner `2` are not above the
corner `3` and the cap `4`. -/
private theorem quadLim {L : Letters} (P : Pos L) (R : Rows30 L) (s0 : 0 < L.s) (sp : L.s < L.p) (p1 : L.p ≤ 1) (t0 : 0 < L.t)
    (tq : L.t < L.q) (dle : L.d1 ≤ 1) {u w : ℝ} (su : L.s ≤ u) (up : u ≤ L.p) (w0 : 0 ≤ w) (wt : w ≤ L.t) (wu : u + w ≤ 1) :
    let v : ℝ × ℝ × ℝ := (1, -u, -w)
    0 ≤ L.dot vw v ∧ 0 ≤ L.dot L.uW v ∧ L.dot (0, 1, 0) v ≤ L.dot vw v ∧ L.dot (0, 1, 0) v ≤ L.dot L.uW v / L.om := by
  intro v
  set β0 := (L.s + L.p) / 2 with hβ0
  have sβ : L.s < β0 := by rw [hβ0]; linarith
  have βp : β0 < L.p := by rw [hβ0]; linarith
  set α0 := min L.t (1 - β0) / 2 with hα0
  have m0 : 0 < min L.t (1 - β0) := lt_min t0 (by linarith)
  have a00 : 0 < α0 := by rw [hα0]; linarith
  have a0t : α0 < L.t := by rw [hα0]; linarith [min_le_left L.t (1 - β0)]
  have a01 : α0 + β0 < 1 := by rw [hα0]; linarith [min_le_right L.t (1 - β0)]
  set v1 : ℝ × ℝ × ℝ := (1, -β0, -α0) with hv1
  have key : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      let z : ℝ × ℝ × ℝ := (1, -u + θ * (-β0 - -u), -w + θ * (-α0 - -w))
      0 ≤ L.dot vw z ∧ 0 ≤ L.dot L.uW z / L.om ∧ L.dot (0, 1, 0) z ≤ L.dot vw z ∧ L.dot (0, 1, 0) z ≤ L.dot L.uW z / L.om := by
    intro θ θ0 θ1 z
    set β := u + θ * (β0 - u) with hβ
    set α := w + θ * (α0 - w) with hα
    have θ1' : 0 ≤ 1 - θ := sub_nonneg.2 θ1
    have sb : L.s < β := by
      have h1 := mul_pos θ0 (sub_pos.2 sβ)
      have h2 := mul_nonneg θ1' (sub_nonneg.2 su)
      rw [hβ]; linear_combination h2 + h1
    have bp : β < L.p := by
      have h1 := mul_pos θ0 (sub_pos.2 βp)
      have h2 := mul_nonneg θ1' (sub_nonneg.2 up)
      rw [hβ]; linear_combination h2 + h1
    have αpos : 0 < α := by
      have h1 := mul_pos θ0 a00
      have h2 := mul_nonneg θ1' w0
      rw [hα]; linear_combination h2 + h1
    have αt : α < L.t := by
      have h1 := mul_pos θ0 (sub_pos.2 a0t)
      have h2 := mul_nonneg θ1' (sub_nonneg.2 wt)
      rw [hα]; linear_combination h2 + h1
    have ab : α + β < 1 := by
      have h1 := mul_pos θ0 (sub_pos.2 a01)
      have h2 := mul_nonneg θ1' (sub_nonneg.2 wu)
      rw [hα, hβ]; linear_combination h2 + h1
    have c1 : L.d1 * (1 - α - β) < 1 := by
      have := mul_le_of_le_one_left (show 0 ≤ 1 - α - β by linarith) dle
      linarith
    have c2 : L.b31 * α < L.d3 := by
      have := (lt_div_iff₀ P.b31).1 αt
      linarith
    have c3 : L.d2 < L.b21 * β := by
      have := (div_lt_iff₀ P.b21).1 sb
      linarith
    have c4 : L.d1 * α < L.b13 := by
      have := (lt_div_iff₀ P.d1).1 (αt.trans tq)
      linarith
    have c5 : L.d1 * β < L.b12 := by
      have := (lt_div_iff₀ P.d1).1 bp
      linarith
    have k := R.p312.quad α β αpos (s0.trans sb) ab c1 c2 c3 c4 c5
    simp only [h_rot] at k
    have i1 : perm231 (perm231 1) = 3 := by decide
    have i3 : perm231 (perm231 3) = 2 := by decide
    have i5 : perm231 (perm231 5) = 4 := by decide
    rw [i1, i3, i5, h_three, h_four P, h_two] at k
    have e : ((1 : ℝ), -β, -α) = z := by
      simp only [z, hα, hβ, Prod.mk.injEq, true_and]
      constructor <;> ring
    rwa [e] at k
  have lin : ∀ (f : ℝ × ℝ × ℝ) (θ : ℝ), L.dot f (1, -u + θ * (-β0 - -u), -w + θ * (-α0 - -w)) =
      L.dot f v + θ * (L.dot f v1 - L.dot f v) := by
    intro f θ; simp only [Letters.dot, v, hv1]; ring
  have g1 : 0 ≤ L.dot vw v := lim0 (b := L.dot vw v1 - L.dot vw v) fun θ a b => by
    rw [← lin]; exact (key θ a b).1
  have g2 : 0 ≤ L.dot L.uW v / L.om := lim0 (b := (L.dot L.uW v1 - L.dot L.uW v) / L.om) fun θ a b => by
    have := (key θ a b).2.1
    rw [lin] at this
    linear_combination this
  have g3 : 0 ≤ L.dot vw v - L.dot (0, 1, 0) v :=
    lim0 (b := (L.dot vw v1 - L.dot vw v) - (L.dot (0, 1, 0) v1 - L.dot (0, 1, 0) v)) fun θ a b => by
      have := (key θ a b).2.2.1
      rw [lin, lin] at this
      linear_combination this
  have g4 : 0 ≤ L.dot L.uW v / L.om - L.dot (0, 1, 0) v :=
    lim0 (b := (L.dot L.uW v1 - L.dot L.uW v) / L.om - (L.dot (0, 1, 0) v1 - L.dot (0, 1, 0) v)) fun θ a b => by
      have := (key θ a b).2.2.2
      rw [lin, lin] at this
      linear_combination this
  refine ⟨g1, ?_, sub_nonneg.1 g3, sub_nonneg.1 g4⟩
  have := mul_nonneg g2 P.om.le
  rwa [div_mul_cancel₀ _ P.om.ne'] at this

/-- The inequalities between the numbers of the shape, and six comparisons of heights, at the scalar products of the edges at the
hub. -/
private theorem heightRows (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ) (hS : Solid x)
    (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃)
    (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c1 : d₁ ≤ 1) (c3 : 1 ≤ d₃) (h12 : b₁₂ ≤ d₁) (h13 : b₁₃ ≤ d₁)
    (h23 : b₂₃ < d₂) (hN : ¬ IsLocallyRupert (univ.image x))
    (l m w a b : ℝ³) (hl : l = x 1 - x 0) (hm : m = x 2 - x 0) (hw : w = x 3 - x 0) (ha : a = l - w) (hb : b = m - w)
    (s p r h t H j z : ℝ) (hs : s = d₂ / b₂₁) (hp : p = b₁₂ / d₁) (hr : r = b₂₃ / d₂) (hh : h = d₃ / b₃₂) (ht : t = d₃ / b₃₁)
    (hH : H = h / t) (hj : j = h / d₃) (hz : z = s / d₂) :
    (0 < d₁ ∧ 0 < d₂ ∧ 0 < d₃ ∧ 0 < b₂₁ ∧ 0 < b₃₁ ∧ 1 < 1 - d₂ + b₂₁ + b₂₃ ∧ 1 < 1 - d₃ + b₃₁ + b₃₂ ∧ b₃₁ < 1 - d₃ + b₃₁ + b₃₂ - 1) ∧
    (0 < s ∧ s < p ∧ p ≤ 1 ∧ 0 < h ∧ h < r ∧ r < 1 ∧ 0 < H ∧ 0 < j ∧ j ≤ h ∧ 0 < z) ∧
    0 < -⟪w, b⟫ ∧ 0 ≤ ⟪w, a⟫ + s * -⟪w, b⟫ ∧ 0 ≤ s * ⟪b, b⟫ - ⟪l, b⟫ - -⟪w, b⟫ ∧
    0 ≤ H * (⟪l, a⟫ - p * ⟪l, b⟫) + (⟪l, b⟫ + -⟪w, b⟫) - p * ⟪b, b⟫ + (1 - h) * (⟪w, a⟫ + p * -⟪w, b⟫) ∧
    (1 - h + (1 - d₁) * j) * ⟪l, a⟫ ≤ (1 - p * d₁ * j) * ⟪l, b⟫ ∧
    (1 - s * (1 - r) + z) * ((H + (1 - h)) * ⟪l, l⟫ + ⟪l, b⟫ - (1 - h) * ⟪l, a⟫) ≤
      (H + (1 - h) + j) * ((1 - s * (1 - r)) * ⟪l, l⟫ - s * (⟪l, b⟫ - (1 - r) * ⟪l, a⟫)) := by
  subst a b l m w
  obtain ⟨L, hL⟩ : ∃ L : Letters, L = ⟨d₁, b₁₂, b₁₃, d₂, b₂₁, b₂₃, d₃, b₃₁, b₃₂, ⟪x 1 - x 0, x 1 - x 0⟫, ⟪x 2 - x 0, x 2 - x 0⟫,
      ⟪x 3 - x 0, x 3 - x 0⟫, ⟪x 1 - x 0, x 2 - x 0⟫, ⟪x 1 - x 0, x 3 - x 0⟫, ⟪x 2 - x 0, x 3 - x 0⟫⟩ := ⟨_, rfl⟩
  have M : Model x L := by
    subst hL; exact ⟨hS.injective, hS, n1, n2, n3, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e1 : L.d1 = d₁ := by rw [hL]
  have e2 : L.d2 = d₂ := by rw [hL]
  have e3 : L.d3 = d₃ := by rw [hL]
  have es : L.s = s := by rw [hs, hL]; rfl
  have et : L.t = t := by rw [ht, hL]; rfl
  have eh : L.η = h := by rw [hh, hL]; rfl
  have ep : L.p = p := by rw [hp, hL]; rfl
  have er : L.r = r := by rw [hr, hL]; rfl
  have eH : H = L.η / L.t := by rw [hH, eh, et]
  have ej : j = L.η / L.d3 := by rw [hj, eh, e3]
  have ez : z = L.s / L.d2 := by rw [hz, es, e2]
  have R := rows30 M hN
  have e21 : b₂₁ = L.b21 := by rw [hL]
  have e23' : b₂₃ = L.b23 := by rw [hL]
  have e31' : b₃₁ = L.b31 := by rw [hL]
  have e32' : b₃₂ = L.b32 := by rw [hL]
  rw [eH, ej, ez, ← es, ← eh, ← ep, ← er, ← e1, ← e2, ← e3, e21, e23', e31', e32']
  -- the numbers
  obtain ⟨d, b, Tn, ⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9⟩ := M.tent
  have d10 : 0 < L.d1 := a1 ▸ Tn.ci.d0
  have d20 : 0 < L.d2 := a4 ▸ Tn.cj.d0
  have d30 : 0 < L.d3 := a7 ▸ Tn.ck.d0
  have b120 : 0 < L.b12 := a2 ▸ Tn.ci.b0
  have b130 : 0 < L.b13 := a3 ▸ Tn.ci.b1
  have b210 : 0 < L.b21 := a5 ▸ Tn.cj.b0
  have b230 : 0 < L.b23 := a6 ▸ Tn.cj.b1
  have b310 : 0 < L.b31 := a8 ▸ Tn.ck.b0
  have b320 : 0 < L.b32 := a9 ▸ Tn.ck.b1
  have p12 : L.d1 * L.d2 < L.b12 * L.b21 := by rw [a1, a2, a4, a5]; exact Tn.ij
  have p13 : L.d1 * L.d3 < L.b13 * L.b31 := by rw [a1, a3, a7, a8]; exact Tn.ik
  have p23 : L.d2 * L.d3 < L.b23 * L.b32 := by rw [a4, a6, a7, a9]; exact Tn.jk
  have l12 : L.b12 ≤ L.d1 := by rw [hL]; exact h12
  have l13 : L.b13 ≤ L.d1 := by rw [hL]; exact h13
  have l23 : L.b23 < L.d2 := by rw [hL]; exact h23
  have dle : L.d1 ≤ 1 := e1 ▸ c1
  have d31 : 1 ≤ L.d3 := e3 ▸ c3
  have h21 : L.d2 < L.b21 :=
    lt_of_mul_lt_mul_left (p12.trans_le (mul_le_mul_of_nonneg_right l12 b210.le)) d10.le
  have h31 : L.d3 < L.b31 :=
    lt_of_mul_lt_mul_left (p13.trans_le (mul_le_mul_of_nonneg_right l13 b310.le)) d10.le
  have h32 : L.d3 < L.b32 :=
    lt_of_mul_lt_mul_left (p23.trans_le (mul_le_mul_of_nonneg_right l23.le b320.le)) d20.le
  have D2 : 1 < L.D2 := by
    have k := one_lt_D Tn M.inj hN
    unfold Letters.D2; rw [a4, a5, a6]; exact k
  have D1 : 1 < L.D1 := by
    have k := one_lt_D Tn.rot M.inj hN
    unfold Letters.D1; rw [a1, a2, a3]; simp only [Minimality.TricappedInterval.D] at k; linarith
  have D3 : 1 < L.D3 := by
    have k := one_lt_D Tn.rot.rot M.inj hN
    unfold Letters.D3; rw [a7, a8, a9]; simp only [Minimality.TricappedInterval.D] at k; linarith
  have fold1 : 1 ≤ L.d2 / L.b21 + L.d3 / L.b31 := by
    have k := folds Tn.rot M.inj hN
    rw [a4, a5, a7, a8]; linarith
  have P : Pos L := ⟨d10, d20, d30, b210, b310, b320, div_pos (zero_lt_one.trans D1) d10, div_pos (zero_lt_one.trans D2) b210,
    div_pos (zero_lt_one.trans D3) b310⟩
  have s0 : 0 < L.s := div_pos d20 b210
  have sp : L.s < L.p := by
    unfold Letters.s Letters.p
    rw [div_lt_div_iff₀ b210 d10]; linarith
  have p1 : L.p ≤ 1 := (div_le_one d10).2 l12
  have t0 : 0 < L.t := div_pos d30 b310
  have tq : L.t < L.q := by
    unfold Letters.t Letters.q
    rw [div_lt_div_iff₀ b310 d10]; linarith
  have η0 : 0 < L.η := div_pos d30 b320
  have ηr : L.η < L.r := by
    unfold Letters.η Letters.r
    rw [div_lt_div_iff₀ b320 d20]; linarith
  have r1 : L.r < 1 := (div_lt_one d20).2 l23
  have st : 1 ≤ L.s + L.t := fold1
  have j0 : 0 < L.η / L.d3 := div_pos η0 d30
  have jh : L.η / L.d3 ≤ L.η := div_le_self η0.le d31
  have H0 : 0 < L.η / L.t := div_pos η0 t0
  have gap : L.b31 < L.D3 - 1 := by unfold Letters.D3; linarith
  refine ⟨⟨d10, d20, d30, b210, b310, D2, D3, gap⟩, ⟨s0, sp, p1, η0, ηr, r1, H0, j0, jh, div_pos s0 d20⟩, ?_⟩
  -- the corner `3` against the corner `2`
  have f0 : ⟪x 2 - x 0, x 3 - x 0⟫ < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    Minimality.PathInTheBasePlane.acute_base Tn M.inj hN (by rw [← a4, ← a5]; exact h21) (by rw [← a7, ← a9]; exact h32)
  rw [← M.g23, ← M.g33] at f0
  have ic : ∀ π : Equiv.Perm (Fin 7), univ.image (x ∘ π) = univ.image x := fun π => by
    rw [← Finset.image_image, Finset.image_univ_equiv]
  -- the views at the limits
  have qs := quadLim P R s0 sp p1 t0 tq dle (u := L.s) (w := 1 - L.s) le_rfl sp.le (by linarith) (by linarith) (by linarith)
  have qp := quadLim P R s0 sp p1 t0 tq dle (u := L.p) (w := 1 - L.p) sp.le le_rfl (by linarith) (by linarith) (by linarith)
  -- levels in the base plane
  have rB : (L.b32 - (L.d1 + L.d3 - 1)) * (L.g11 - L.g13) ≤ (L.b32 - L.b12) * (L.g12 - L.g13) := by
    have k := (levelsInTheBasePlaneOfTricappedNoperts x _ _ _ _ _ _ _ _ _ M.solid M.k1 M.k2 M.k3 l12 l13 l23.le hN).1
      (by linarith) (by linarith)
    dsimp only at k
    rw [← M.g11, ← M.g12, ← M.g13] at k
    linear_combination k
  -- the two caps in the other order
  have rFL : L.dot L.uW (1, 0, 0) / L.om ≤ L.dot L.uM (1, 0, 0) / L.mu := by
    have k : ⟪x 1 - x 0, x 4⟫ ≤ ⟪x 1 - x 0, x 6⟫ := by
      by_contra hc
      have N' := M.rot
      refine hN ?_
      rw [← ic perm231]
      refine tricappedWithCapsInTheOtherOrderIsLocallyRupert (x ∘ perm231) _ _ _ _ _ _ _ _ _ N'.solid N'.k1 N'.k2 N'.k3 ?_ ?_
        (Or.inr ?_) (not_le.1 hc)
      · exact l23.le
      · exact dle
      · exact l23
    have u : U x 1 0 0 = x 1 - x 0 := by simp [U]
    rw [← h_four P, ← h_six P, ← M.height, ← M.height, u, inner_sub_right, inner_sub_right]
    linarith
  have ex : ⟪x 1 - x 0, (x 1 - x 0) - (x 3 - x 0)⟫ = L.g11 - L.g13 := by rw [inner_sub_right, ← M.g11, ← M.g13]
  have ey : ⟪x 1 - x 0, (x 2 - x 0) - (x 3 - x 0)⟫ = L.g12 - L.g13 := by rw [inner_sub_right, ← M.g12, ← M.g13]
  have eU : ⟪x 3 - x 0, (x 1 - x 0) - (x 3 - x 0)⟫ = L.g13 - L.g33 := by
    rw [inner_sub_right, real_inner_comm (x 1 - x 0), ← M.g13, ← M.g33]
  have ef : -⟪x 3 - x 0, (x 2 - x 0) - (x 3 - x 0)⟫ = L.g33 - L.g23 := by
    rw [inner_sub_right, real_inner_comm (x 2 - x 0), ← M.g23, ← M.g33, neg_sub]
  have eB : ⟪(x 2 - x 0) - (x 3 - x 0), (x 2 - x 0) - (x 3 - x 0)⟫ = L.g22 - 2 * L.g23 + L.g33 := by
    rw [real_inner_sub_sub_self, ← M.g22, ← M.g23, ← M.g33]
  rw [ex, ey, eU, ef, eB, ← M.g11]
  have eH1 : L.η / L.t * L.k = 1 := by
    have := b310.ne'
    have := b320.ne'
    have := d30.ne'
    unfold Letters.η Letters.t Letters.k; field_simp
  have eHt : L.η / L.t * L.t = L.η := div_mul_cancel₀ _ t0.ne'
  have emu : L.mu = 1 - L.s * (1 - L.r) + L.s / L.d2 := by rw [mu_eq P, Letters.c]; ring
  have eom : L.η / L.t * L.om = L.η / L.t + (1 - L.η) + L.η / L.d3 := by
    rw [om_eq P, Letters.K]
    linear_combination eH1 - eHt + (L.d3)⁻¹ * eHt
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · have i := qs.1
    simp only [Letters.dot, vw] at i
    linear_combination i
  · have i := qs.2.2.1
    simp only [Letters.dot, vw] at i
    linear_combination i
  · have i := mul_nonneg H0.le qp.2.1
    simp only [Letters.dot, Letters.uW] at i
    linear_combination i + (L.g12 - L.p * L.g22 - (1 - L.p) * L.g23) * eH1 -
      (L.g13 - L.p * L.g23 - (1 - L.p) * L.g33) * eHt
  · have i := mul_le_mul_of_nonneg_left rB (div_pos one_pos b320).le
    have e : 1 / L.b32 * (L.b32 - (L.d1 + L.d3 - 1)) = 1 - L.η + (1 - L.d1) * (L.η / L.d3) := by
      have := b320.ne'
      have := d30.ne'
      unfold Letters.η; field_simp; ring
    have e' : 1 / L.b32 * (L.b32 - L.b12) = 1 - L.p * L.d1 * (L.η / L.d3) := by
      have := b320.ne'
      have := d30.ne'
      have := d10.ne'
      unfold Letters.η Letters.p; field_simp
    rwa [← mul_assoc, ← mul_assoc, e, e'] at i
  -- the caps `4` and `6` along the edge to the corner `1`
  · have i := (div_le_div_iff₀ P.om P.mu).1 rFL
    have i' := mul_le_mul_of_nonneg_left i H0.le
    have l : L.η / L.t * L.dot L.uW (1, 0, 0) =
        (L.η / L.t + (1 - L.η)) * L.g11 + (L.g12 - L.g13) - (1 - L.η) * (L.g11 - L.g13) := by
      simp only [Letters.dot, Letters.uW]
      linear_combination L.g12 * eH1 - L.g13 * eHt
    have r' : L.dot L.uM (1, 0, 0) = (1 - L.s * (1 - L.r)) * L.g11 - L.s * (L.g12 - L.g13 - (1 - L.r) * (L.g11 - L.g13)) := by
      simp only [Letters.dot, Letters.uM]; ring
    rw [← emu, ← eom, ← l, ← r']
    linear_combination i'

/-- **A pentagonal outline and a plane through at most three of its corners.** The heights `δ i` of the corners have one peak above the level
`e` and one valley below it. The outline may run in either direction. -/
private theorem plane_of_outline {x : Fin 7 → ℝ³} {u : ℝ³} {r : ZMod 5 → Fin 7} (hr : Function.Injective r)
    (h : HasOutline x u r) (δ : ZMod 5 → ℝ) (hδ : ∀ i, ⟪u, x (r i) - x 0⟫ = δ i) (e : ℝ)
    (card : ∃ a b : ZMod 5, a ≠ b ∧ δ a ≠ e ∧ δ b ≠ e) (p : ZMod 5) (hp0 : e ≤ δ p)
    (hp : ∀ i, e < δ i → i ≠ p → i ≠ p + 1 → δ i < δ (i - 1) ∨ δ i < δ (i + 1)) (q : ZMod 5)
    (hq : ∀ i, δ i < e → i ≠ q → i ≠ q + 1 → δ (i - 1) < δ i ∨ δ (i + 1) < δ i) : IsLocallyRupert (univ.image x) := by
  have card : #{i | δ i = e} ≤ 3 := by
    obtain ⟨a, b, ab, na, nb⟩ := card
    have card3 : ∀ (S : Finset (ZMod 5)) (a b : ZMod 5), a ≠ b → a ∉ S → b ∉ S → S.card ≤ 3 := by decide
    exact card3 _ a b ab (fun k => na (mem_filter.1 k).2) fun k => nb (mem_filter.1 k).2
  have val : ∀ i, ⟪u, x (r i)⟫ = δ i + ⟪u, x 0⟫ := fun i => by rw [← hδ, inner_sub_right]; ring
  have ccw : ∀ (w : ℝ³) (r : ZMod 5 → Fin 7), LeverPentagon.Ccw x w r →
      ∀ (i : ZMod 5) (k : Fin 7), k ≠ r i → k ≠ r (i + 1) → 0 < det3 (x (r (i + 1)) - x (r i)) (x k - x (r i)) w :=
    fun _ _ hw => hw
  have main : ∀ (w : ℝ³) (r : ZMod 5 → Fin 7), Function.Injective r → LeverPentagon.Ccw x w r →
      ∀ i, ∀ v ∈ univ.image x, v ≠ x (r i) → v ≠ x (r (i + 1)) → 0 < det3 (x (r (i + 1)) - x (r i)) (v - x (r i)) w := by
    intro w r _ hw i v hv v1 v2
    obtain ⟨k, -, rfl⟩ := mem_image.1 hv
    exact ccw w r hw i k (fun e => v1 (e ▸ rfl)) fun e => v2 (e ▸ rfl)
  have inj : ∀ w (r : ZMod 5 → Fin 7), Function.Injective r → LeverPentagon.Ccw x w r → Function.Injective fun i => x (r i) := by
    intro w r hr hw i j hij
    by_contra hne
    have hij : x (r i) = x (r j) := hij
    have next : ∀ i : ZMod 5, i + 1 + 1 ≠ i ∧ i + 1 + 1 ≠ i + 1 := by decide
    by_cases h1 : j = i + 1
    · subst h1
      have := ccw w r hw i (r (i + 1 + 1)) (hr.ne (next i).1) (hr.ne (next i).2)
      rw [← hij, sub_self] at this
      simp [det3] at this
    · have := ccw w r hw i (r j) (hr.ne (Ne.symm hne)) (hr.ne h1)
      rw [← hij, sub_self] at this
      simp [det3] at this
  have mem : ∀ i, x i ∈ univ.image x := fun i => mem_image_of_mem _ (mem_univ _)
  have level : ∀ i, (⟪u, x (r i)⟫ = e + ⟪u, x 0⟫) = (δ i = e) := fun i => by rw [val]; exact propext (add_left_inj _)
  rcases LeverPentagon.ccw_or (by norm_num) hr h with hw | hw
  · refine planeViewIsLocallyRupert _ u (e + ⟪u, x 0⟫) 5 inferInstance (fun i => x (r i)) (by norm_num) (inj u r hr hw)
      (fun i => mem _) (main u r hr hw) ?_ ⟨p, ?_, fun i hi i1 i2 => ?_⟩ ⟨q, fun i hi i1 i2 => ?_⟩
    · exact le_trans (le_of_eq (congrArg Finset.card (filter_congr fun i _ => Iff.of_eq (level i)))) card
    · rw [val]; linarith
    · simp only [val] at hi ⊢
      exact (hp i (by linarith) i1 i2).imp (fun k => by linarith) fun k => by linarith
    · simp only [val] at hi ⊢
      exact (hq i (by linarith) i1 i2).imp (fun k => by linarith) fun k => by linarith
  · -- the same outline in the other direction
    have rev : ∀ (i : ZMod 5) (j : Fin 7), j ≠ r (-i) → j ≠ r (-(i + 1)) → 0 < LeverPentagon.S x u (r (-i)) (r (-(i + 1))) j := by
      intro i j j1 j2
      have := ccw (-u) r hw (-(i + 1)) j j2 (by rwa [show -(i + 1) + 1 = -i by abel])
      rw [show -(i + 1) + 1 = -i by abel] at this
      have e : det3 (x (r (-i)) - x (r (-(i + 1)))) (x j - x (r (-(i + 1)))) (-u) =
          det3 (x (r (-(i + 1))) - x (r (-i))) (x j - x (r (-i))) u := by
        simp only [det3, PiLp.sub_apply, PiLp.neg_apply]; ring
      rwa [e] at this
    have hr' : Function.Injective fun i : ZMod 5 => r (-i) := hr.comp neg_injective
    have a1 : ∀ i : ZMod 5, -(i - 1) = -i + 1 := fun i => by abel
    have a2 : ∀ i : ZMod 5, -(i + 1) = -i - 1 := fun i => by abel
    have peak : ∃ p' : ZMod 5, e ≤ δ (-p') ∧ ∀ i, e < δ (-i) → i ≠ p' → i ≠ p' + 1 → -i ≠ p ∧ -i ≠ p + 1 := by
      have ex : ∀ k i : ZMod 5, i ≠ -(k + 1) → i ≠ -(k + 1) + 1 → -i ≠ k ∧ -i ≠ k + 1 := by decide
      have ex' : ∀ k i : ZMod 5, i ≠ -k → i ≠ -k + 1 → -i ≠ k := by decide
      rcases le_or_gt e (δ (p + 1)) with c | c
      · exact ⟨-(p + 1), by rwa [neg_neg], fun i _ i1 i2 => ex p i i1 i2⟩
      · refine ⟨-p, by rwa [neg_neg], fun i hi i1 i2 => ⟨ex' p i i1 i2, fun k => ?_⟩⟩
        rw [k] at hi; linarith
    obtain ⟨p', hp1, hp2⟩ := peak
    refine planeViewIsLocallyRupert _ u (e + ⟪u, x 0⟫) 5 inferInstance (fun i => x (r (-i))) (by norm_num) (inj u _ hr' rev)
      (fun i => mem _) (main u _ hr' rev) ?_ ⟨p', ?_, fun i hi i1 i2 => ?_⟩ ⟨-(q + 1), fun i hi i1 i2 => ?_⟩
    · refine le_trans (card_le_card_of_injOn (fun i => -i) (fun i hi => ?_) neg_injective.injOn) card
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
      rwa [level] at hi
    · rw [val]; linarith
    · simp only [val] at hi ⊢
      have h' : e < δ (-i) := by linarith
      have k := hp2 i h' i1 i2
      rw [a1, a2]
      exact (hp (-i) h' k.1 k.2).symm.imp (fun k => by linarith) fun k => by linarith
    · have ex : ∀ k i : ZMod 5, i ≠ -(k + 1) → i ≠ -(k + 1) + 1 → -i ≠ k ∧ -i ≠ k + 1 := by decide
      simp only [val] at hi ⊢
      have k := ex q i i1 i2
      rw [a1, a2]
      exact (hq (-i) (by linarith) k.1 k.2).symm.imp (fun k => by linarith) fun k => by linarith

/-- The case `b₂₃ < d₂`, by the views in which the corners `2` and `3` have the same height. -/
private theorem locallyRupert (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ)
    (hS : ∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} :
      Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m)
    (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃)
    (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c1 : d₁ ≤ 1) (c3 : 1 ≤ d₃) (h12 : b₁₂ ≤ d₁) (h13 : b₁₃ ≤ d₁)
    (h23 : b₂₃ < d₂) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  have hS' : Solid x := hS
  set l := x 1 - x 0 with hl
  set m := x 2 - x 0 with hm
  set w := x 3 - x 0 with hw
  set a := l - w with ha
  set b := m - w with hb
  set s := d₂ / b₂₁ with hs
  set p := b₁₂ / d₁ with hp
  set r := b₂₃ / d₂ with hr
  set h := d₃ / b₃₂ with hh
  set t := d₃ / b₃₁ with ht
  set H := h / t with hH
  set j := h / d₃ with hj
  set z := s / d₂ with hz
  obtain ⟨⟨d10, d20, d30, b210, b310, D2, D3, gap⟩, ⟨s0, sp, p1, h0, hr', r1, H0, j0, jh, z0⟩, f0, rA, rE, rC, rB, rF⟩ :=
    heightRows x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS' n1 n2 n3 c1 c3 h12 h13 h23 hN l m w a b hl hm hw ha hb s p r h t H j z hs hp hr hh ht
      hH hj hz
  have zb : z * b₂₁ = 1 := by
    have := d20.ne'
    have := b210.ne'
    rw [hz, hs]; field_simp
  have jH : j / H * b₃₁ = 1 := by
    have := d30.ne'
    have := b310.ne'
    have : b₃₂ ≠ 0 := fun k => by rw [hh, k, div_zero] at h0; exact h0.false
    rw [hj, hH, hh, ht]; field_simp
  -- the scalar products
  set c11 := ⟪l, l⟫ with g11
  set c22 := ⟪m, m⟫ with g22
  set c33 := ⟪w, w⟫ with g33
  set c12 := ⟪l, m⟫ with g12
  set c13 := ⟪l, w⟫ with g13
  set c23 := ⟪m, w⟫ with g23
  have g21 : ⟪m, l⟫ = c12 := real_inner_comm _ _
  have g31 : ⟪w, l⟫ = c13 := real_inner_comm _ _
  have g32 : ⟪w, m⟫ = c23 := real_inner_comm _ _
  set X := ⟪l, a⟫ with hX
  set y := ⟪l, b⟫ with hy
  set V := ⟪w, a⟫ with hV
  set f := -⟪w, b⟫ with hf
  set B := ⟪b, b⟫ with hB
  have eX : X = c11 - c13 := by rw [hX, ha, inner_sub_right]
  have ey : y = c12 - c13 := by rw [hy, hb, inner_sub_right]
  have eV : V = c13 - c33 := by rw [hV, ha, inner_sub_right, g31]
  have ef : f = c33 - c23 := by rw [hf, hb, inner_sub_right, g32, neg_sub]
  have eB : B = c22 - 2 * c23 + c33 := by rw [hB, hb, real_inner_sub_sub_self]
  have hx := hS'.injective
  have l0 : l ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
  have T0 : 0 < c11 := real_inner_self_pos.2 l0
  have b0 : b ≠ 0 := fun k => by rw [hf, k, inner_zero_right, neg_zero] at f0; exact f0.false
  have B0 : 0 < B := real_inner_self_pos.2 b0
  have gram : (y + f) ^ 2 ≤ B * (X - V) := by
    have k := real_inner_mul_inner_self_le a b
    have e1 : ⟪a, b⟫ = y + f := by rw [hf, hy, ha, inner_sub_left]; ring
    have e2 : ⟪a, a⟫ = X - V := by rw [hX, hV, ← inner_sub_left, ← ha]
    rw [e1, e2] at k
    linear_combination k
  obtain ⟨y0, KB, cmp⟩ := key s0 sp p1 h0 hr' r1 d10.le c1 H0 j0 jh z0 f0 B0 T0 gram rA rE rC rB rF
  have s1 : s < 1 := sp.trans_le p1
  -- the faces
  obtain ⟨n016, h016⟩ := hS {0, 1, 6} (by decide)
  obtain ⟨n014, h014⟩ := hS {0, 1, 4} (by decide)
  obtain ⟨n024, h024⟩ := hS {0, 2, 4} (by decide)
  obtain ⟨n036, h036⟩ := hS {0, 3, 6} (by decide)
  obtain ⟨n123, h123⟩ := hS {1, 2, 3} (by decide)
  obtain ⟨n124, h124⟩ := hS {1, 2, 4} (by decide)
  obtain ⟨n136, h136⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨n235, h235⟩ := hS {2, 3, 5} (by decide)
  set v4 := x 4 - x 0 with h4v
  set v5 := x 5 - x 0 with h5v
  set v6 := x 6 - x 0 with h6v
  set D₁ := 1 - d₁ + b₁₂ + b₁₃ with hD1
  set D₂ := 1 - d₂ + b₂₁ + b₂₃ with hD2
  set D₃ := 1 - d₃ + b₃₁ + b₃₂ with hD3
  have E1 : b₁₂ • m + b₁₃ • w = d₁ • l + D₁ • v5 := by
    have k : x 0 + b₁₂ • x 2 + b₁₃ • x 3 = d₁ • x 1 + (1 + b₁₂ + b₁₃ - d₁) • x 5 := n1
    rw [hm, hw, hl, h5v, hD1]; linear_combination (norm := module) k
  have E2 : b₂₁ • l + b₂₃ • w = d₂ • m + D₂ • v6 := by
    have k : x 0 + b₂₁ • x 1 + b₂₃ • x 3 = d₂ • x 2 + (1 + b₂₁ + b₂₃ - d₂) • x 6 := n2
    rw [hm, hw, hl, h6v, hD2]; linear_combination (norm := module) k
  have E3 : b₃₁ • l + b₃₂ • m = d₃ • w + D₃ • v4 := by
    have k : x 0 + b₃₁ • x 1 + b₃₂ • x 2 = d₃ • x 3 + (1 + b₃₁ + b₃₂ - d₃) • x 4 := n3
    rw [hm, hw, hl, h4v, hD3]; linear_combination (norm := module) k
  -- the normals
  have diff : ∀ (n : ℝ³) (i k : Fin 7), ⟪n, x i - x k⟫ = ⟪n, x i - x 0⟫ - ⟪n, x k - x 0⟫ := fun n i k => by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have zero : ∀ n : ℝ³, ⟪n, x 0 - x 0⟫ = 0 := fun n => by rw [sub_self, inner_zero_right]
  have app : ∀ (n u v u' v' : ℝ³) (α β γ δ : ℝ), α • u + β • v = γ • u' + δ • v' →
      α * ⟪n, u⟫ + β * ⟪n, v⟫ = γ * ⟪n, u'⟫ + δ * ⟪n, v'⟫ := fun n u v u' v' α β γ δ e => by
    have := congrArg (fun y => ⟪n, y⟫) e
    simpa only [inner_add_right, real_inner_smul_right] using this
  have r2 : b₂₃ = r * d₂ := by rw [hr, div_mul_cancel₀ _ d20.ne']
  have s2 : d₂ = s * b₂₁ := by rw [hs, div_mul_cancel₀ _ b210.ne']
  have b320 : b₃₂ ≠ 0 := fun k => by rw [hh, k, div_zero] at h0; exact h0.false
  have h3 : d₃ = h * b₃₂ := by rw [hh, div_mul_cancel₀ _ b320]
  have t3 : d₃ = t * b₃₁ := by rw [ht, div_mul_cancel₀ _ b310.ne']
  have t0 : 0 < t := div_pos d30 b310
  have f136 : ∃ c : ℝ, 0 < c ∧ ⟪n136, l⟫ = c ∧ ⟪n136, w⟫ = c ∧ d₂ * ⟪n136, m⟫ = (d₂ - 1) * c := by
    have o3 := on h136 3 1
    have o6 := on h136 6 1
    have o0 := off h136 0 1
    rw [diff, ← hw, ← hl] at o3
    rw [diff, ← h6v, ← hl] at o6
    rw [diff, zero, ← hl] at o0
    have k := app n136 _ _ _ _ _ _ _ _ E2
    have e3 : ⟪n136, w⟫ = ⟪n136, l⟫ := by linarith
    have e6 : ⟪n136, v6⟫ = ⟪n136, l⟫ := by linarith
    rw [e3, e6] at k
    exact ⟨_, by linarith, rfl, e3, by rw [hD2] at k; linear_combination -k⟩
  have f016 : ∃ c : ℝ, c < 0 ∧ ⟪n016, l⟫ = 0 ∧ ⟪n016, w⟫ = c ∧ ⟪n016, m⟫ = r * c := by
    have o1 := on h016 1 0
    have o6 := on h016 6 0
    have o3 := off h016 3 0
    rw [← hl] at o1
    rw [← h6v] at o6
    rw [← hw] at o3
    have k := app n016 _ _ _ _ _ _ _ _ E2
    rw [o1, o6, r2] at k
    exact ⟨_, o3, o1, rfl, mul_left_cancel₀ d20.ne' (by linear_combination -k)⟩
  have f036 : ∃ c : ℝ, c < 0 ∧ ⟪n036, w⟫ = 0 ∧ ⟪n036, m⟫ = c ∧ ⟪n036, l⟫ = s * c := by
    have o3 := on h036 3 0
    have o6 := on h036 6 0
    have o2 := off h036 2 0
    rw [← hw] at o3
    rw [← h6v] at o6
    rw [← hm] at o2
    have k := app n036 _ _ _ _ _ _ _ _ E2
    rw [o3, o6] at k
    exact ⟨_, o2, o3, rfl, mul_left_cancel₀ b210.ne' (by linear_combination k + ⟪n036, m⟫ * s2)⟩
  have f123 : ∃ c : ℝ, 0 < c ∧ ⟪n123, l⟫ = c ∧ ⟪n123, m⟫ = c ∧ ⟪n123, w⟫ = c := by
    have o2 := on h123 2 1
    have o3 := on h123 3 1
    have o0 := off h123 0 1
    rw [diff, ← hm, ← hl] at o2
    rw [diff, ← hw, ← hl] at o3
    rw [diff, zero, ← hl] at o0
    exact ⟨_, by linarith, rfl, by linarith, by linarith⟩
  have f235 : ∃ c : ℝ, 0 < c ∧ ⟪n235, m⟫ = c ∧ ⟪n235, w⟫ = c ∧ d₁ * ⟪n235, l⟫ = (d₁ - 1) * c := by
    have o3 := on h235 3 2
    have o5 := on h235 5 2
    have o0 := off h235 0 2
    rw [diff, ← hw, ← hm] at o3
    rw [diff, ← h5v, ← hm] at o5
    rw [diff, zero, ← hm] at o0
    have k := app n235 _ _ _ _ _ _ _ _ E1
    have e3 : ⟪n235, w⟫ = ⟪n235, m⟫ := by linarith
    have e5 : ⟪n235, v5⟫ = ⟪n235, m⟫ := by linarith
    rw [e3, e5] at k
    exact ⟨_, by linarith, rfl, e3, by rw [hD1] at k; linear_combination -k⟩
  have f124 : ∃ c : ℝ, 0 < c ∧ ⟪n124, l⟫ = c ∧ ⟪n124, m⟫ = c ∧ d₃ * ⟪n124, w⟫ = (d₃ - 1) * c := by
    have o2 := on h124 2 1
    have o4 := on h124 4 1
    have o0 := off h124 0 1
    rw [diff, ← hm, ← hl] at o2
    rw [diff, ← h4v, ← hl] at o4
    rw [diff, zero, ← hl] at o0
    have k := app n124 _ _ _ _ _ _ _ _ E3
    have e2 : ⟪n124, m⟫ = ⟪n124, l⟫ := by linarith
    have e4 : ⟪n124, v4⟫ = ⟪n124, l⟫ := by linarith
    rw [e2, e4] at k
    exact ⟨_, by linarith, rfl, e2, by rw [hD3] at k; linear_combination -k⟩
  have f024 : ∃ c : ℝ, c < 0 ∧ ⟪n024, m⟫ = 0 ∧ ⟪n024, l⟫ = c ∧ t * ⟪n024, w⟫ = c := by
    have o2 := on h024 2 0
    have o4 := on h024 4 0
    have o1 := off h024 1 0
    rw [← hm] at o2
    rw [← h4v] at o4
    rw [← hl] at o1
    have k := app n024 _ _ _ _ _ _ _ _ E3
    rw [o2, o4] at k
    exact ⟨_, o1, o2, rfl, mul_left_cancel₀ b310.ne' (by linear_combination -k - ⟪n024, w⟫ * t3)⟩
  have f014 : ∃ c : ℝ, c < 0 ∧ ⟪n014, l⟫ = 0 ∧ ⟪n014, w⟫ = c ∧ ⟪n014, m⟫ = h * c := by
    have o1 := on h014 1 0
    have o4 := on h014 4 0
    have o3 := off h014 3 0
    rw [← hl] at o1
    rw [← h4v] at o4
    rw [← hw] at o3
    have k := app n014 _ _ _ _ _ _ _ _ E3
    rw [o1, o4] at k
    exact ⟨_, o3, o1, rfl, mul_left_cancel₀ b320 (by linear_combination k + ⟪n014, w⟫ * h3)⟩
  -- the views
  clear_value X y V f B c11 c22 c33 c12 c13 c23
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → ℝ, Y = fun δ => y / (B - δ * (y + f)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ → ℝ³, U = fun δ => (1 + δ * Y δ) • l + (-(Y δ)) • m + ((1 - δ) * Y δ) • w := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun δ => (c11 - X) + Y δ * (f + δ * V) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun δ => X - Y δ * ((y + f) - δ * (X - V)) := ⟨_, rfl⟩
  have nU : ∀ (n : ℝ³) δ, ⟪n, U δ⟫ = (1 + δ * Y δ) * ⟪n, l⟫ + (-(Y δ)) * ⟪n, m⟫ + ((1 - δ) * Y δ) * ⟪n, w⟫ := fun n δ => by
    simp only [hU, inner_add_right, real_inner_smul_right]
  have Ul : ∀ δ, ⟪U δ, l⟫ = (1 + δ * Y δ) * c11 + (-(Y δ)) * c12 + ((1 - δ) * Y δ) * c13 := fun δ => by
    rw [real_inner_comm, nU, ← g11, ← g12, ← g13]
  have Um : ∀ δ, ⟪U δ, m⟫ = (1 + δ * Y δ) * c12 + (-(Y δ)) * c22 + ((1 - δ) * Y δ) * c23 := fun δ => by
    rw [real_inner_comm, nU, g21, ← g22, ← g23]
  have Uw : ∀ δ, ⟪U δ, w⟫ = (1 + δ * Y δ) * c13 + (-(Y δ)) * c23 + ((1 - δ) * Y δ) * c33 := fun δ => by
    rw [real_inner_comm, nU, g31, g32, ← g33]
  -- the pentagons
  have views : ∀ δ, 0 < δ → δ < 1 →
      U δ ≠ 0 ∧ ⟪U δ, w⟫ = E δ ∧ ⟪U δ, m⟫ = E δ ∧ ⟪U δ, l⟫ = E δ + A δ ∧ 0 < E δ + (1 + δ * Y δ) * A δ ∧
      D₂ * ⟪U δ, v6⟫ = D₂ * E δ + (b₂₁ * A δ - E δ) ∧ D₃ * ⟪U δ, v4⟫ = D₃ * E δ + (b₃₁ * A δ - E δ) ∧
      (δ < 1 - r → HasOutline x (U δ) ![1, 6, 3, 2, 4]) ∧
      (1 - h < δ → HasOutline x (U δ) ![0, 6, 3, 2, 4]) := by
    intro δ δ0 δ1
    obtain ⟨D0, Y0, N1, sIJ⟩ := coeffs s1 f0 y0 rE KB δ0 δ1
    have eY : y / (B - δ * (y + f)) = Y δ := by rw [hY]
    rw [eY] at Y0 N1 sIJ
    have YD : Y δ * (B - δ * (y + f)) = y := by rw [← eY, div_mul_cancel₀ _ D0.ne']
    have N0 : 0 < (1 - δ) * Y δ := mul_pos (by linarith) Y0
    have I1 : 1 < 1 + δ * Y δ := by linarith [mul_pos δ0 Y0]
    obtain ⟨c, c0, e1, e2, e3⟩ := f123
    have u123 : 0 < ⟪n123, U δ⟫ := by
      rw [nU, e1, e2, e3]
      exact lt_of_lt_of_eq c0 (by ring)
    have U0 : U δ ≠ 0 := fun k => by rw [k, inner_zero_right] at u123; exact u123.false
    have Uw' : ⟪U δ, w⟫ = E δ := by
      rw [Uw]; simp only [hE]; rw [eX, ef, eV]; ring
    have Um' : ⟪U δ, m⟫ = E δ := by
      rw [← Uw', Um, Uw]
      rw [ey, eB, ef] at YD
      linear_combination (-1 : ℝ) * YD
    have Ul' : ⟪U δ, l⟫ = E δ + A δ := by
      rw [Ul]; simp only [hE, hA]; rw [ey] at YD ⊢; rw [eX, ef, eV]; ring
    have UU : ⟪U δ, U δ⟫ = E δ + (1 + δ * Y δ) * A δ := by
      conv_lhs => rw [nU]
      rw [Ul', Um', Uw']; ring
    have h6 : D₂ * ⟪U δ, v6⟫ = D₂ * E δ + (b₂₁ * A δ - E δ) := by
      have k := app (U δ) _ _ _ _ _ _ _ _ E2
      rw [Ul', Um', Uw'] at k
      rw [hD2] at k ⊢; linear_combination -k
    have h4 : D₃ * ⟪U δ, v4⟫ = D₃ * E δ + (b₃₁ * A δ - E δ) := by
      have k := app (U δ) _ _ _ _ _ _ _ _ E3
      rw [Ul', Um', Uw'] at k
      rw [hD3] at k ⊢; linear_combination -k
    have u136 : δ < 1 → 0 < ⟪n136, U δ⟫ := fun _ => by
      obtain ⟨c, c0, e1, e2, e3⟩ := f136
      refine pos_of_mul_pos_right (?_ : 0 < d₂ * ⟪n136, U δ⟫) d20.le
      have e : d₂ * ⟪n136, U δ⟫ = c * (d₂ + Y δ) := by
        rw [nU, e1, e2]; linear_combination (-(Y δ)) * e3
      rw [e]; exact mul_pos c0 (add_pos d20 Y0)
    have u036 : ⟪n036, U δ⟫ < 0 := by
      obtain ⟨c, c0, e1, e2, e3⟩ := f036
      have e : ⟪n036, U δ⟫ = c * (s * (1 + δ * Y δ) - Y δ) := by rw [nU, e1, e2, e3]; ring
      rw [e]; exact mul_neg_of_neg_of_pos c0 (sub_pos.2 sIJ)
    have u235 : ⟪n235, U δ⟫ < 0 := by
      obtain ⟨c, c0, e1, e2, e3⟩ := f235
      refine neg_of_mul_neg_right (?_ : d₁ * ⟪n235, U δ⟫ < 0) d10.le
      have e : d₁ * ⟪n235, U δ⟫ = c * (d₁ - (1 + δ * Y δ)) := by
        rw [nU, e1, e2]; linear_combination (1 + δ * Y δ) * e3
      rw [e]; exact mul_neg_of_pos_of_neg c0 (by linarith)
    have u124 : 0 < ⟪n124, U δ⟫ := by
      obtain ⟨c, c0, e1, e2, e3⟩ := f124
      refine pos_of_mul_pos_right (?_ : 0 < d₃ * ⟪n124, U δ⟫) d30.le
      have e : d₃ * ⟪n124, U δ⟫ = c * (d₃ - (1 - δ) * Y δ) := by
        rw [nU, e1, e2]; linear_combination ((1 - δ) * Y δ) * e3
      rw [e]; exact mul_pos c0 (by linarith)
    have u024 : ⟪n024, U δ⟫ < 0 := by
      obtain ⟨c, c0, e1, e2, e3⟩ := f024
      refine neg_of_mul_neg_right (?_ : t * ⟪n024, U δ⟫ < 0) t0.le
      have e : t * ⟪n024, U δ⟫ = c * (t * (1 + δ * Y δ) + (1 - δ) * Y δ) := by
        rw [nU, e1, e2]; linear_combination ((1 - δ) * Y δ) * e3
      rw [e]; exact mul_neg_of_neg_of_pos c0 (add_pos (mul_pos t0 (by linarith)) N0)
    have u016 : ⟪n016, U δ⟫ = ⟪n016, w⟫ * (Y δ * (1 - r - δ)) := by
      obtain ⟨c, c0, e1, e2, e3⟩ := f016
      rw [nU, e1, e2, e3]; ring
    have u014 : ⟪n014, U δ⟫ = ⟪n014, w⟫ * (Y δ * (1 - h - δ)) := by
      obtain ⟨c, c0, e1, e2, e3⟩ := f014
      rw [nU, e1, e2, e3]; ring
    have w016 : ⟪n016, w⟫ < 0 := by
      obtain ⟨c, c0, -, e2, -⟩ := f016
      rwa [e2]
    have w014 : ⟪n014, w⟫ < 0 := by
      obtain ⟨c, c0, -, e2, -⟩ := f014
      rwa [e2]
    have s63 : Side x (U δ) 6 3 := side h136 h036 (u136 δ1) u036 6 3
    have s32 : Side x (U δ) 3 2 := side h123 h235 u123 u235 3 2
    have s24 : Side x (U δ) 2 4 := side h124 h024 u124 u024 2 4
    refine ⟨U0, Uw', Um', Ul', UU ▸ real_inner_self_pos.2 U0, h6, h4, fun dr => ?_, fun dh => ?_⟩
    · have n016' : ⟪n016, U δ⟫ < 0 := by
        rw [u016]; exact mul_neg_of_neg_of_pos w016 (mul_pos Y0 (by linarith))
      have n014' : ⟪n014, U δ⟫ < 0 := by
        rw [u014]; exact mul_neg_of_neg_of_pos w014 (mul_pos Y0 (by linarith))
      exact outline5 U0 (side h136 h016 (u136 δ1) n016' 1 6) s63 s32 s24 (side h124 h014 u124 n014' 4 1)
    · have p016 : 0 < ⟪n016, U δ⟫ := by
        rw [u016]; exact mul_pos_of_neg_of_neg w016 (mul_neg_of_pos_of_neg Y0 (by linarith))
      have p014 : 0 < ⟪n014, U δ⟫ := by
        rw [u014]; exact mul_pos_of_neg_of_neg w014 (mul_neg_of_pos_of_neg Y0 (by linarith))
      exact outline5 U0 (side h016 h036 p016 u036 0 6) s63 s32 s24 (side h014 h024 p014 u024 4 0)
  -- the two ends
  have D20 : 0 < D₂ := zero_lt_one.trans D2
  have D30 : 0 < D₃ := zero_lt_one.trans D3
  have cont : ∀ δ₀ : ℝ, B - δ₀ * (y + f) ≠ 0 → ContinuousAt A δ₀ ∧ ContinuousAt E δ₀ := by
    intro δ₀ k
    have cY : ContinuousAt Y δ₀ := by rw [hY]; exact continuousAt_const.div (by fun_prop) k
    rw [hA, hE]
    exact ⟨continuousAt_const.sub (cY.mul (by fun_prop)), continuousAt_const.add (cY.mul (by fun_prop))⟩
  have ev : ∀ (g : ℝ → ℝ) (δ₀ : ℝ), ContinuousAt g δ₀ → 0 < g δ₀ → ∀ᶠ δ in 𝓝[>] δ₀, 0 < g δ :=
    fun g δ₀ cg g0 => (cg.eventually (lt_mem_nhds g0)).filter_mono nhdsWithin_le_nhds
  have below : ∀ δ₀ c : ℝ, δ₀ < c → ∀ᶠ δ in 𝓝[>] δ₀, δ < c := fun δ₀ c k =>
    (eventually_lt_nhds k).filter_mono nhdsWithin_le_nhds
  have inj : Function.Injective (![1, 6, 3, 2, 4] : Fin 5 → Fin 7) := by decide
  have inj' : Function.Injective (![0, 6, 3, 2, 4] : Fin 5 → Fin 7) := by decide
  have v3 : x 3 - x 0 = w := hw.symm
  have v2 : x 2 - x 0 = m := hm.symm
  have v1 : x 1 - x 0 = l := hl.symm
  by_cases first : 0 < X - y / B * (y + f) - z * ((c11 - X) + y / B * f)
  · have Y00 : Y 0 = y / B := by simp only [hY, zero_mul, sub_zero]
    have A00 : A 0 = X - y / B * (y + f) := by simp only [hA, Y00, zero_mul, sub_zero]
    have E00 : E 0 = (c11 - X) + y / B * f := by simp only [hE, Y00, zero_mul, add_zero]
    rw [← A00, ← E00] at first
    have g1 : 0 < b₂₁ * A 0 - E 0 := by
      have k := mul_pos b210 first
      have e : b₂₁ * (A 0 - z * E 0) = b₂₁ * A 0 - E 0 := by linear_combination (-(E 0)) * zb
      rwa [e] at k
    have EA : 0 < E 0 + A 0 := by
      have e : E 0 + A 0 = c11 - y ^ 2 / B := by rw [A00, E00]; field_simp; ring
      have e' : ⟪U 0, U 0⟫ = E 0 + A 0 := by
        have YD : Y 0 * B = y := by rw [Y00, div_mul_cancel₀ _ B0.ne']
        have Uw' : ⟪U 0, w⟫ = E 0 := by
          rw [Uw]; simp only [hE]; rw [eX, ef, eV]; ring
        have Um' : ⟪U 0, m⟫ = E 0 := by
          rw [← Uw', Um, Uw]
          rw [ey, eB] at YD
          linear_combination (-1 : ℝ) * YD
        have Ul' : ⟪U 0, l⟫ = E 0 + A 0 := by
          rw [Ul]; simp only [hE, hA]; rw [ey] at YD ⊢; rw [eX, ef, eV]; ring
        conv_lhs => rw [nU]
        rw [Ul', Um', Uw']; ring
      have U0 : U 0 ≠ 0 := by
        intro k
        have k' : ⟪n123, U 0⟫ = 0 := by rw [k, inner_zero_right]
        obtain ⟨c, c0, e1, e2, e3⟩ := f123
        rw [nU, e1, e2, e3] at k'
        have : c = 0 := by linear_combination k'
        exact c0.ne' this
      exact e' ▸ real_inner_self_pos.2 U0
    have A0' : 0 < A 0 := by
      by_contra k
      rw [not_lt] at k
      have := mul_nonpos_of_nonneg_of_nonpos b210.le k
      linarith
    have g3 : 0 < (D₃ - b₃₁) * A 0 + E 0 := by
      have := mul_pos (show 0 < D₃ - b₃₁ - 1 by linarith) A0'
      linarith
    obtain ⟨cA, cE⟩ := cont 0 (by rw [zero_mul, sub_zero]; exact B0.ne')
    have all : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 - r ∧ 0 < b₂₁ * A δ - E δ ∧ 0 < A δ ∧ 0 < (D₃ - b₃₁) * A δ + E δ := by
      filter_upwards [self_mem_nhdsWithin, below 0 (1 - r) (by linarith),
        ev (fun δ => b₂₁ * A δ - E δ) 0 ((continuousAt_const.mul cA).sub cE) g1, ev A 0 cA A0',
        ev (fun δ => (D₃ - b₃₁) * A δ + E δ) 0 ((continuousAt_const.mul cA).add cE) g3] with δ a1 a2 a3 a4 a5
      exact ⟨a1, a2, a3, a4, a5⟩
    obtain ⟨δ, δ0, δr, k1, k2, k3⟩ := all.exists
    have r0 : 0 < r := h0.trans hr'
    obtain ⟨-, Uw', Um', Ul', -, h6, h4, out, -⟩ := views δ δ0 (by linarith)
    have H6 : E δ < ⟪U δ, v6⟫ := lt_of_mul_lt_mul_left (by linarith) D20.le
    have H4 : ⟪U δ, v4⟫ < E δ + A δ := by
      refine lt_of_mul_lt_mul_left ?_ D30.le
      have e : D₃ * (E δ + A δ) - D₃ * ⟪U δ, v4⟫ = (D₃ - b₃₁) * A δ + E δ := by rw [h4]; ring
      linarith
    refine hN (plane_of_outline inj (out δr) ![E δ + A δ, ⟪U δ, v6⟫, E δ, E δ, ⟪U δ, v4⟫] (fun i => ?_) (E δ) ?_ 0 ?_
      (fun i hi i0 i1 => ?_) 4 (fun i hi i0 i1 => ?_))
    · fin_cases i
      · change ⟪U δ, x 1 - x 0⟫ = E δ + A δ
        rw [v1, Ul']
      · rfl
      · change ⟪U δ, x 3 - x 0⟫ = E δ
        rw [v3, Uw']
      · change ⟪U δ, x 2 - x 0⟫ = E δ
        rw [v2, Um']
      · rfl
    · refine ⟨0, 1, by decide, ?_, ?_⟩
      · change E δ + A δ ≠ E δ
        exact fun q => by linarith
      · change ⟪U δ, v6⟫ ≠ E δ
        exact fun q => by linarith
    · change E δ ≤ E δ + A δ
      linarith
    · fin_cases i
      · exact absurd rfl i0
      · exact absurd rfl i1
      · exact absurd (show E δ < E δ from hi) (lt_irrefl _)
      · exact absurd (show E δ < E δ from hi) (lt_irrefl _)
      · exact Or.inr H4
    · fin_cases i
      · exact absurd rfl i1
      · exact absurd (show ⟪U δ, v6⟫ < E δ from hi) (not_lt.2 H6.le)
      · exact absurd (show E δ < E δ from hi) (lt_irrefl _)
      · exact absurd (show E δ < E δ from hi) (lt_irrefl _)
      · exact absurd rfl i0
  · set η := 1 - h with hη
    have r1' : r < 1 := r1
    have η0 : 0 < η := by rw [hη]; linarith
    have η1 : η < 1 := by rw [hη]; linarith
    have K0 : 0 < y + f := by linarith
    have D0 : 0 < B - η * (y + f) := by
      have := mul_le_of_le_one_left K0.le η1.le
      linarith
    have neg : A η - j / H * E η < 0 := by
      have β0 : 0 < 1 + η / H + j / H := by
        have := div_pos η0 H0
        have := div_pos j0 H0
        linarith
      have α0 : 0 < 1 - s * (1 - r) + z := by
        have := mul_le_of_le_one_right s0.le (show 1 - r ≤ 1 by linarith [h0.trans hr'])
        linarith
      have k : (A η - j / H * E η) / (1 + η / H + j / H) < 0 := by
        simp only [hA, hE, hY]
        exact cmp.trans_le (div_nonpos_of_nonpos_of_nonneg (not_lt.1 first) α0.le)
      by_contra c
      exact (div_nonneg (not_lt.1 c) β0.le).not_gt k
    have g1 : 0 < E η - b₃₁ * A η := by
      have k := mul_neg_of_pos_of_neg b310 neg
      have e : b₃₁ * (A η - j / H * E η) = b₃₁ * A η - E η := by linear_combination (-(E η)) * jH
      linarith
    have g2 : 0 < (D₃ - 1) * E η + b₃₁ * A η := by
      obtain ⟨-, -, -, -, UU, -, -, -, -⟩ := views η η0 η1
      have I1 : 1 ≤ 1 + η * Y η := by
        have := mul_nonneg η0.le (div_pos y0 D0).le
        rw [hY]
        change 1 ≤ 1 + η * (y / (B - η * (y + f)))
        linarith
      have E0 : 0 < E η := by
        by_contra c
        rw [not_lt] at c
        have a1 : A η ≤ 0 := by
          by_contra c'
          have := mul_pos b310 (not_le.1 c')
          linarith
        have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 + η * Y η by linarith) a1
        linarith
      have EA : -(E η) < A η := by
        by_contra c
        rw [not_lt] at c
        have := mul_le_mul_of_nonpos_right I1 (show A η ≤ 0 by linarith)
        linarith
      have a1 := mul_pos (show 0 < D₃ - 1 - b₃₁ by linarith) E0
      have a2 := mul_lt_mul_of_pos_left EA b310
      linarith
    obtain ⟨cA, cE⟩ := cont η D0.ne'
    have all : ∀ᶠ δ in 𝓝[>] η, η < δ ∧ δ < 1 ∧ 0 < E δ - b₃₁ * A δ ∧ 0 < (D₃ - 1) * E δ + b₃₁ * A δ := by
      filter_upwards [self_mem_nhdsWithin, below η 1 η1, ev (fun δ => E δ - b₃₁ * A δ) η (cE.sub (continuousAt_const.mul cA)) g1,
        ev (fun δ => (D₃ - 1) * E δ + b₃₁ * A δ) η ((continuousAt_const.mul cE).add (continuousAt_const.mul cA)) g2]
        with δ a1 a2 a3 a4
      exact ⟨a1, a2, a3, a4⟩
    obtain ⟨δ, δη, δ1, k1, k2⟩ := all.exists
    obtain ⟨-, Uw', Um', -, -, -, h4, -, out⟩ := views δ (η0.trans δη) δ1
    have H4 : 0 < ⟪U δ, v4⟫ := pos_of_mul_pos_right (by linarith) D30.le
    have H4' : ⟪U δ, v4⟫ < E δ := lt_of_mul_lt_mul_left (by linarith) D30.le
    set p' : Fin 5 := if E δ ≤ ⟪U δ, v6⟫ then 1 else 2 with hp'
    refine hN (plane_of_outline inj' (out δη) ![0, ⟪U δ, v6⟫, E δ, E δ, ⟪U δ, v4⟫] (fun i => ?_) (E δ) ?_ p' ?_
      (fun i hi i0 i1 => ?_) 0 (fun i hi i0 i1 => ?_))
    · fin_cases i
      · change ⟪U δ, x 0 - x 0⟫ = 0
        rw [zero]
      · rfl
      · change ⟪U δ, x 3 - x 0⟫ = E δ
        rw [v3, Uw']
      · change ⟪U δ, x 2 - x 0⟫ = E δ
        rw [v2, Um']
      · rfl
    · refine ⟨0, 4, by decide, ?_, ?_⟩
      · change 0 ≠ E δ
        exact fun q => by linarith
      · change ⟪U δ, v4⟫ ≠ E δ
        exact fun q => by linarith
    · by_cases c : E δ ≤ ⟪U δ, v6⟫
      · rw [hp', ite_eq_left c]; exact c
      · rw [hp', ite_eq_right c]; exact le_refl (E δ)
    · fin_cases i
      · exact absurd (show E δ < 0 from hi) (by linarith)
      · by_cases c : E δ ≤ ⟪U δ, v6⟫
        · rw [hp', ite_eq_left c] at i0; exact absurd rfl i0
        · exact absurd (show E δ < ⟪U δ, v6⟫ from hi) (by linarith)
      · exact absurd (show E δ < E δ from hi) (lt_irrefl _)
      · exact absurd (show E δ < E δ from hi) (lt_irrefl _)
      · exact absurd (show E δ < ⟪U δ, v4⟫ from hi) (not_lt.2 H4'.le)
    · fin_cases i
      · exact absurd rfl i0
      · exact absurd rfl i1
      · exact absurd (show E δ < E δ from hi) (lt_irrefl _)
      · exact absurd (show E δ < E δ from hi) (lt_irrefl _)
      · exact Or.inr H4

end MinimalityExtra.TricappedBaseLevel

namespace MinimalityExtra

open TricappedBaseLevel

theorem tricappedWithSmallFirstNumberAndLargeThirdNumberIsLocallyRupert :
    TricappedWithSmallFirstNumberAndLargeThirdNumberIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1 c3 h12 h13 h23
  rcases h23.lt_or_eq with h23 | e23
  · exact locallyRupert x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1 c3 h12 h13 h23
  obtain ⟨L, hL⟩ : ∃ L : Letters, L = ⟨d₁, b₁₂, b₁₃, d₂, b₂₁, b₂₃, d₃, b₃₁, b₃₂, ⟪x 1 - x 0, x 1 - x 0⟫, ⟪x 2 - x 0, x 2 - x 0⟫,
      ⟪x 3 - x 0, x 3 - x 0⟫, ⟪x 1 - x 0, x 2 - x 0⟫, ⟪x 1 - x 0, x 3 - x 0⟫, ⟪x 2 - x 0, x 3 - x 0⟫⟩ := ⟨_, rfl⟩
  have M : Model x L := by
    have hs : Solid x := hS
    subst hL
    exact ⟨hs.injective, hs, n1, n2, n3, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have N := M.rot
  rw [show univ.image x = univ.image (x ∘ perm231) by rw [← Finset.image_image, Finset.image_univ_equiv]]
  rcases c1.lt_or_eq with d11 | d11
  · refine tricappedWithFaceParallelToABaseEdgeIsLocallyRupert (x ∘ perm231) _ _ _ _ _ _ N.solid N.k1 N.k3 ?_ (Or.inl ?_)
    all_goals subst hL
    exacts [e23, d11.ne]
  · refine tricappedWithTwoParallelFacesIsLocallyRupert (x ∘ perm231) _ _ _ _ _ _ _ _ _ N.solid N.k1 N.k2 N.k3 ?_ ?_ (Or.inl ?_)
    all_goals subst hL
    exacts [e23, d11, h13.trans d11.le]

end MinimalityExtra

namespace MinimalityExtra.TricappedBaseLevel

/-- A solid that satisfies all conditions. -/
private noncomputable def sample : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[25/49, 75/98, -15/49], !₂[-25/59, 75/236, 61/236], !₂[20/21, -10/21, 2/7]]

private theorem sample_face (t : Finset (Fin 7)) (m : ℝ³) (h : ∀ i ∈ t, ∀ j, (j ∈ t → ⟪m, sample j⟫ = ⟪m, sample i⟫) ∧
    (j ∉ t → ⟪m, sample j⟫ < ⟪m, sample i⟫)) : ∃ m, IsOuterNormal sample t m := ⟨m, h⟩

example : ∃ x : Fin 7 → ℝ³, (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} :
      Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) ∧
    IsCapWithNumbers x 1 2 3 5 (1/2) (3/8) (61/200) ∧ IsCapWithNumbers x 2 1 3 6 2 4 (6/5) ∧
    IsCapWithNumbers x 3 1 2 4 10 (50/3) 25 := by
  refine ⟨sample, fun t ht => ?_, ?_, ?_, ?_⟩
  · simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine sample_face _ !₂[0, -15/49, -75/98] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[0, -2/7, -10/21] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[-15/49, 0, -25/49] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[-61/236, 0, -25/59] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[-75/236, -25/59, 0] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[-10/21, -20/21, 0] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[1, 1, 1] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[15/49, 15/49, 27/98] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[10/21, 5/21, 10/21] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[-25/59, 25/59, 25/59] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
  all_goals
    unfold IsCapWithNumbers
    ext k
    fin_cases k <;> simp [sample] <;> norm_num

end MinimalityExtra.TricappedBaseLevel
