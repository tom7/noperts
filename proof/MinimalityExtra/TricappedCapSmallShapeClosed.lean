module

public import MinimalityExtra.TricappedCapDirectionRows
public import MinimalityExtra.LinearMotion
public import MinimalityExtra.PathInTheBasePlane
public import MinimalityExtra.NextToAHubEdge
public import MinimalityExtra.TricappedCapSmallShapeAlgebra

/-!
# Shape tests for a tricapped tetrahedron whose first cap number is at most one

The outer face at the cap `5` of the solid does not pass behind the hub (`d₁ ≤ 1`), those at the other two caps do not pass in front of it
(`1 ≤ d₂`, `1 ≤ d₃`). If the solid is not locally Rupert, then its shape passes some tests, whatever its lengths and angles.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.TricappedRows
  Minimality.CapSmall

namespace MinimalityExtra

/-- The upper bound of `d₂` without the view through the hub. -/
def CapSmallPlainBoundTest (d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ) : Prop :=
  PlainBoundTest (d₂ / b₂₁) (b₂₃ / d₂) (d₃ / b₃₂) (d₃ / b₃₂ / (d₃ / b₃₁)) (d₃ / b₃₂ / d₃) d₂

/-- The quadrilateral views of the numbering `3 1 2` at the limit direction `l - u m - w' w`: the hub and the corner `2` are not above the
corner `3` and the cap `4`. -/
private theorem quadLim {L : Letters} (P : Pos L) (R : Rows30 L) (T : Minimality.HubW.Ratios L.s L.p L.q L.t L.η L.r L.k)
    (dle : L.d1 ≤ 1) {u w : ℝ} (su : L.s ≤ u) (up : u ≤ L.p) (w0 : 0 ≤ w) (wt : w ≤ L.t) (wu : u + w ≤ 1) :
    let v : ℝ × ℝ × ℝ := (1, -u, -w)
    0 ≤ L.dot vw v ∧ 0 ≤ L.dot L.uW v ∧ L.dot (0, 1, 0) v ≤ L.dot vw v ∧ L.dot (0, 1, 0) v ≤ L.dot L.uW v / L.om := by
  intro v
  set β0 := (L.s + L.p) / 2 with hβ0
  have sβ : L.s < β0 := by rw [hβ0]; linarith [T.sp]
  have βp : β0 < L.p := by rw [hβ0]; linarith [T.sp]
  set α0 := min L.t (1 - β0) / 2 with hα0
  have m0 : 0 < min L.t (1 - β0) := lt_min T.t0 (by linarith [T.p1])
  have a00 : 0 < α0 := by rw [hα0]; linarith
  have a0t : α0 < L.t := by rw [hα0]; linarith [min_le_left L.t (1 - β0), T.t0]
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
      linarith [T.s0]
    have c2 : L.b31 * α < L.d3 := by
      have := (lt_div_iff₀ P.b31).1 αt
      linarith
    have c3 : L.d2 < L.b21 * β := by
      have := (div_lt_iff₀ P.b21).1 sb
      linarith
    have c4 : L.d1 * α < L.b13 := by
      have := (lt_div_iff₀ P.d1).1 (αt.trans T.tq)
      linarith
    have c5 : L.d1 * β < L.b12 := by
      have := (lt_div_iff₀ P.d1).1 bp
      linarith
    have k := R.p312.quad α β αpos (T.s0.trans sb) ab c1 c2 c3 c4 c5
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

/-- The inequalities between the numbers of the shape, and `CapSmallRows` at the scalar products of the edges at the hub. -/
theorem capSmall_rows (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ) (hS : Solid x)
    (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃)
    (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c1 : d₁ ≤ 1) (c2 : 1 ≤ d₂) (c3 : 1 ≤ d₃) (h12 : b₁₂ < d₁) (h13 : b₁₃ < d₁)
    (h23 : b₂₃ < d₂) (hN : ¬ IsLocallyRupert (univ.image x)) :
    Numbers d₁ (d₂ / b₂₁) (b₁₂ / d₁) (b₁₃ / d₁) (b₂₃ / d₂) (d₃ / b₃₂) (d₃ / b₃₂ / (d₃ / b₃₁)) (d₃ / b₃₂ / d₃) ∧
      0 < d₂ / b₂₁ / d₂ ∧
      CapSmallRows d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ ⟪x 1 - x 0, (x 1 - x 0) - (x 3 - x 0)⟫ ⟪x 1 - x 0, (x 2 - x 0) - (x 3 - x 0)⟫
        ⟪x 3 - x 0, (x 1 - x 0) - (x 3 - x 0)⟫ (-⟪x 3 - x 0, (x 2 - x 0) - (x 3 - x 0)⟫)
        ⟪(x 2 - x 0) - (x 3 - x 0), (x 2 - x 0) - (x 3 - x 0)⟫ ⟪x 1 - x 0, x 1 - x 0⟫ := by
  unfold CapSmallRows
  set s := d₂ / b₂₁
  set p := b₁₂ / d₁
  set q := b₁₃ / d₁
  set r := b₂₃ / d₂
  set h := d₃ / b₃₂
  set H := h / (d₃ / b₃₁)
  set j := h / d₃
  set z := s / d₂
  obtain ⟨L, hL⟩ : ∃ L : Letters, L = ⟨d₁, b₁₂, b₁₃, d₂, b₂₁, b₂₃, d₃, b₃₁, b₃₂, ⟪x 1 - x 0, x 1 - x 0⟫, ⟪x 2 - x 0, x 2 - x 0⟫,
      ⟪x 3 - x 0, x 3 - x 0⟫, ⟪x 1 - x 0, x 2 - x 0⟫, ⟪x 1 - x 0, x 3 - x 0⟫, ⟪x 2 - x 0, x 3 - x 0⟫⟩ := ⟨_, rfl⟩
  have M : Model x L := by
    subst hL; exact ⟨hS.injective, hS, n1, n2, n3, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e1 : L.d1 = d₁ := by rw [hL]
  have e2 : L.d2 = d₂ := by rw [hL]
  have e3 : L.d3 = d₃ := by rw [hL]
  have es : L.s = s := by rw [hL]; rfl
  have et : L.t = d₃ / b₃₁ := by rw [hL]; rfl
  have eh : L.η = h := by rw [hL]; rfl
  have ep : L.p = p := by rw [hL]; rfl
  have eq : L.q = q := by rw [hL]; rfl
  have er : L.r = r := by rw [hL]; rfl
  have eH : H = L.η / L.t := by rw [eh, et]
  have ej : j = L.η / L.d3 := by rw [eh, e3]
  have ez : z = L.s / L.d2 := by rw [es, e2]
  have R := rows30 M hN
  rw [eH, ej, ez, ← es, ← eh, ← ep, ← eq, ← er, ← e1, ← e2]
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
  have l12 : L.b12 < L.d1 := by rw [hL]; exact h12
  have l13 : L.b13 < L.d1 := by rw [hL]; exact h13
  have l23 : L.b23 < L.d2 := by rw [hL]; exact h23
  have dle : L.d1 ≤ 1 := e1 ▸ c1
  have d21 : 1 ≤ L.d2 := e2 ▸ c2
  have d31 : 1 ≤ L.d3 := e3 ▸ c3
  have h21 : L.d2 < L.b21 :=
    lt_of_mul_lt_mul_left (p12.trans_le (mul_le_mul_of_nonneg_right l12.le b210.le)) d10.le
  have h31 : L.d3 < L.b31 :=
    lt_of_mul_lt_mul_left (p13.trans_le (mul_le_mul_of_nonneg_right l13.le b310.le)) d10.le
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
  have T : Minimality.HubW.Ratios L.s L.p L.q L.t L.η L.r L.k := by
    refine ⟨div_pos d20 b210, ?_, (div_lt_one d10).2 l12, div_pos d30 b310, ?_, (div_lt_one d10).2 l13, div_pos d30 b320, ?_,
      (div_lt_one d20).2 l23, fold1, ?_⟩
    · unfold Letters.s Letters.p
      rw [div_lt_div_iff₀ b210 d10]; linarith
    · unfold Letters.t Letters.q
      rw [div_lt_div_iff₀ b310 d10]; linarith
    · unfold Letters.η Letters.r
      rw [div_lt_div_iff₀ b320 d20]; linarith
    · unfold Letters.k Letters.η Letters.t
      have := b310.ne'
      have := b320.ne'
      field_simp
  have r0 : 0 < L.r := T.h0.trans T.hr
  have q0 : 0 < L.q := T.t0.trans T.tq
  have p0 : 0 < L.p := T.s0.trans T.sp
  have e23 : L.b23 = L.r * L.d2 := by
    unfold Letters.r; rw [div_mul_cancel₀ _ d20.ne']
  have e13 : L.b13 = L.q * L.d1 := by
    unfold Letters.q; rw [div_mul_cancel₀ _ d10.ne']
  have e31 : L.d3 = L.t * L.b31 := by
    unfold Letters.t; rw [div_mul_cancel₀ _ b310.ne']
  have e32 : L.d3 = L.η * L.b32 := by
    unfold Letters.η; rw [div_mul_cancel₀ _ b320.ne']
  have pq : 1 < L.p + L.q := by
    have k : L.d1 < L.b12 + L.b13 := by unfold Letters.D1 at D1; linarith
    have e : L.p + L.q = (L.b12 + L.b13) / L.d1 := by unfold Letters.p Letters.q; rw [add_div]
    rw [e, one_lt_div d10]; exact k
  have eH1 : L.η / L.t * L.k = 1 := by
    have := b310.ne'
    have := b320.ne'
    have := d30.ne'
    unfold Letters.η Letters.t Letters.k; field_simp
  have eHt : L.η / L.t * L.t = L.η := div_mul_cancel₀ _ T.t0.ne'
  have ejb : L.η / L.d3 * L.b32 = 1 := by
    have := b320.ne'
    have := d30.ne'
    unfold Letters.η; field_simp
  have emu : L.mu = 1 - L.s * (1 - L.r) + L.s / L.d2 := by rw [mu_eq P, Letters.c]; ring
  have eom : L.η / L.t * L.om = L.η / L.t + (1 - L.η) + L.η / L.d3 := by
    rw [om_eq P, Letters.K]
    linear_combination eH1 - eHt + (L.d3)⁻¹ * eHt
  have H0 : 0 ≤ L.η / L.t := (div_pos T.h0 T.t0).le
  have hHle : L.η ≤ L.η / L.t := by
    rw [le_div_iff₀ T.t0]
    exact mul_le_of_le_one_right T.h0.le (T.tq.trans T.q1).le
  have j0 : 0 < L.η / L.d3 := div_pos T.h0 d30
  have jh : L.η / L.d3 ≤ L.η := div_le_self T.h0.le d31
  have N : Numbers L.d1 L.s L.p L.q L.r L.η (L.η / L.t) (L.η / L.d3) :=
    ⟨d10, dle, T.s0, T.sp, T.p1, q0, pq, T.h0, T.hr, T.r1, hHle, j0, jh⟩
  refine ⟨N, div_pos T.s0 d20, ?_⟩
  -- the corner `3` against the corner `2`
  have f0 : ⟪x 2 - x 0, x 3 - x 0⟫ < ⟪x 3 - x 0, x 3 - x 0⟫ :=
    Minimality.PathInTheBasePlane.acute_base Tn M.inj hN (by rw [← a4, ← a5]; exact h21) (by rw [← a7, ← a9]; exact h32)
  rw [← M.g23, ← M.g33] at f0
  have T0 : 0 ≤ L.g11 := by rw [M.g11]; exact real_inner_self_nonneg
  have ic : ∀ π : Equiv.Perm (Fin 7), univ.image (x ∘ π) = univ.image x := fun π => by
    rw [← Finset.image_image, Finset.image_univ_equiv]
  -- the views at the limits
  have qs := quadLim P R T dle (u := L.s) (w := 1 - L.s) le_rfl T.sp.le (by linarith [T.sp, T.p1]) (by linarith [T.st])
    (by linarith)
  have qp := quadLim P R T dle (u := L.p) (w := 1 - L.p) T.sp.le le_rfl (by linarith [T.p1]) (by linarith [T.st, T.sp]) (by linarith)
  have q7 := quadLim P R T dle (u := L.s) (w := 0) le_rfl T.sp.le le_rfl T.t0.le (by linarith [T.sp, T.p1])
  -- the quadrilateral view through the hub at its end `r`
  have quadR : 0 ≤ L.dot L.uL (-(1 - L.r), 1, -L.r) := by
    set β0 := (L.η + L.r) / 2 with hβ0
    have hβ : L.η < β0 := by rw [hβ0]; linarith [T.hr]
    have βr : β0 < L.r := by rw [hβ0]; linarith [T.hr]
    have β1 : β0 < 1 := βr.trans T.r1
    set ε := min ((1 - β0) / 2) (1 / (2 * L.d2)) with hε
    have ε0 : 0 < ε := lt_min (by linarith) (by positivity)
    have εa : ε ≤ (1 - β0) / 2 := min_le_left _ _
    have εb : L.d2 * ε ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left (min_le_right ((1 - β0) / 2) (1 / (2 * L.d2))) d20.le
      have e : L.d2 * (1 / (2 * L.d2)) = 1 / 2 := by
        have := d20.ne'
        field_simp
      linarith
    have key : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → 0 ≤ L.dot L.uL (-(1 - L.r) + θ * (-(1 - β0 - ε) - -(1 - L.r)), 1, -L.r + θ * (-β0 - -L.r)) /
        L.lam := by
      intro θ θ0 θ1
      set β := L.r + θ * (β0 - L.r) with hb
      set α := 1 - β - θ * ε with hα
      have hb1 : L.η < β := by
        have := mul_le_mul_of_nonpos_right θ1 (sub_nonpos.2 βr.le)
        rw [hb]; linarith
      have br : β < L.r := by
        have := mul_neg_of_pos_of_neg θ0 (sub_neg.2 βr)
        rw [hb]; linarith
      have θε : θ * ε ≤ ε := mul_le_of_le_one_left ε0.le θ1
      have θε0 : 0 < θ * ε := mul_pos θ0 ε0
      have α0 : 0 < α := by
        have h1 := mul_nonneg (sub_nonneg.2 θ1) (sub_nonneg.2 T.r1.le)
        have h2 := mul_pos θ0 (show 0 < 1 - β0 - ε by linarith)
        rw [hα, hb]; linear_combination h1 + h2
      have α1 : α ≤ 1 := by rw [hα]; linarith [T.h0]
      have c1' : L.d2 * (1 - α - β) < 1 := by
        have e : 1 - α - β = θ * ε := by rw [hα]; ring
        rw [e]; linarith [mul_le_mul_of_nonneg_left θε d20.le]
      have c2' : L.b12 * α < L.d1 := lt_of_le_of_lt (mul_le_of_le_one_right b120.le α1) l12
      have c3' : L.d3 < L.b32 * β := by
        have := (div_lt_iff₀ b320).1 hb1
        linarith
      have c4' : L.d2 * α < L.b21 := lt_of_le_of_lt (mul_le_of_le_one_right d20.le α1) h21
      have c5' : L.d2 * β < L.b23 := by
        rw [e23]
        have := mul_lt_mul_of_pos_left br d20
        linear_combination this
      have k := R.p123.quad α β α0 (T.h0.trans hb1) (by rw [hα]; linarith) c1' c2' c3' c4' c5'
      dsimp only at k
      rw [h_five P] at k
      have e : (-α, (1 : ℝ), -β) = (-(1 - L.r) + θ * (-(1 - β0 - ε) - -(1 - L.r)), 1, -L.r + θ * (-β0 - -L.r)) := by
        simp only [hα, hb, Prod.mk.injEq, true_and]
        constructor <;> ring
      rw [e] at k
      exact k.2.1
    have lin : ∀ θ : ℝ, L.dot L.uL (-(1 - L.r) + θ * (-(1 - β0 - ε) - -(1 - L.r)), 1, -L.r + θ * (-β0 - -L.r)) =
        L.dot L.uL (-(1 - L.r), 1, -L.r) + θ * (L.dot L.uL (-(1 - β0 - ε), 1, -β0) - L.dot L.uL (-(1 - L.r), 1, -L.r)) := by
      intro θ; simp only [Letters.dot]; ring
    have g : 0 ≤ L.dot L.uL (-(1 - L.r), 1, -L.r) / L.lam :=
      lim0 (b := (L.dot L.uL (-(1 - β0 - ε), 1, -β0) - L.dot L.uL (-(1 - L.r), 1, -L.r)) / L.lam) fun θ a b => by
        have := key θ a b
        rw [lin] at this
        linear_combination this
    have := mul_nonneg g P.lam.le
    rwa [div_mul_cancel₀ _ P.lam.ne'] at this
  -- the two views with a cap against the base
  have rCL : 0 ≤ L.dot L.uL vy := by
    have k := R.p132.capAgainstBase (show L.d3 ≤ L.b32 from h32.le)
    rw [h_swap, show perm132 5 = 5 by decide, h_five P] at k
    have := mul_nonneg k P.lam.le
    rwa [div_mul_cancel₀ _ P.lam.ne'] at this
  have rK : 0 ≤ L.dot L.uM (-1, 0, 1) := by
    have k := (rows M.rot (by rw [ic]; exact hN)).capAgainstBase (show L.d3 ≤ L.b31 from h31.le)
    rw [h_rot, show perm231 5 = 6 by decide, h_six P] at k
    have := mul_nonneg k P.mu.le
    rwa [div_mul_cancel₀ _ P.mu.ne'] at this
  have K : L.g11 - L.g13 - L.s * (L.g12 - L.g13) ≤ L.s * ((L.g33 - L.g23) + (1 - L.r) * (L.g13 - L.g33)) := by
    simp only [Letters.dot, Letters.uM] at rK
    linear_combination rK
  -- levels in the base plane
  have rB : (L.b32 - (L.d1 + L.d3 - 1)) * (L.g11 - L.g13) ≤ (L.b32 - L.b12) * (L.g12 - L.g13) := by
    have k := (levelsInTheBasePlaneOfTricappedNoperts x _ _ _ _ _ _ _ _ _ M.solid M.k1 M.k2 M.k3 l12.le l13.le l23.le hN).1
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
  refine ⟨pq, T0, by linarith, ?_, ?_, ?_, ?_, ?_, K, ?_, ?_, ?_, ?_, ?_⟩
  · have i := qs.1
    simp only [Letters.dot, vw] at i
    linear_combination i
  · have i := qs.2.2.1
    simp only [Letters.dot, vw] at i
    linear_combination i
  · have i := mul_nonneg H0 qp.2.1
    simp only [Letters.dot, Letters.uW] at i
    linear_combination i + (L.g12 - L.p * L.g22 - (1 - L.p) * L.g23) * eH1 -
      (L.g13 - L.p * L.g23 - (1 - L.p) * L.g33) * eHt
  · simp only [Letters.dot, Letters.uL] at quadR
    linear_combination quadR
  · simp only [Letters.dot, Letters.uL, vy] at rCL
    linear_combination rCL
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
    have i' := mul_le_mul_of_nonneg_left i H0
    have l : L.η / L.t * L.dot L.uW (1, 0, 0) =
        (L.η / L.t + (1 - L.η)) * L.g11 + (L.g12 - L.g13) - (1 - L.η) * (L.g11 - L.g13) := by
      simp only [Letters.dot, Letters.uW]
      linear_combination L.g12 * eH1 - L.g13 * eHt
    have r' : L.dot L.uM (1, 0, 0) = (1 - L.s * (1 - L.r)) * L.g11 - L.s * (L.g12 - L.g13 - (1 - L.r) * (L.g11 - L.g13)) := by
      simp only [Letters.dot, Letters.uM]; ring
    rw [← emu, ← eom, ← l, ← r']
    linear_combination i'
  -- the cap `4` against the corner `2` at the end of the range
  · have i := mul_le_mul_of_nonneg_left q7.2.2.2 (mul_nonneg H0 P.om.le)
    have e : L.η / L.t * L.om * (L.dot L.uW (1, -L.s, -0) / L.om) = L.η / L.t * L.dot L.uW (1, -L.s, -0) := by
      have := P.om.ne'
      field_simp
    rw [e, eom] at i
    simp only [Letters.dot, Letters.uW] at i
    linear_combination i + (L.g12 - L.s * L.g22) * eH1 - (L.g13 - L.s * L.g23) * eHt
  -- the view along the edge to the corner `1`
  · intro d1lt
    have N' := M.rot
    have k := (heightsInTheViewAlongAHubEdge (x ∘ perm231) _ _ _ _ _ _ N'.solid N'.k2 N'.k3 d1lt h32 (by rw [ic]; exact hN)).1.2.2
    change ⟪x 1 - x 0, x 3⟫ ≤ ⟪x 1 - x 0, x 6⟫ at k
    have u : U x 1 0 0 = x 1 - x 0 := by simp [U]
    have k' : L.h 1 0 0 3 ≤ L.h 1 0 0 6 := by
      rw [← M.height, ← M.height, u, inner_sub_right, inner_sub_right]; linarith
    rw [h_three, h_six P, le_div_iff₀ P.mu, emu] at k'
    simp only [Letters.dot, Letters.uM, vw] at k'
    linear_combination k'
  -- views through the hub
  · intro wall
    set u := (1 - L.d1) / L.d1 with hu
    have u0 : 0 ≤ u := div_nonneg (by linarith) d10.le
    have ud : u * L.d1 = 1 - L.d1 := div_mul_cancel₀ _ d10.ne'
    set Δ := L.d1 + L.d2 - 1 with hΔ
    have Δ0 : 0 < Δ := by linarith
    have rk : L.r * L.d2 < Δ := by rw [hΔ]; linear_combination wall
    have hub : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → a ≤ L.d1 * (a + c - 1) → c ≤ L.d2 * (a + c - 1) → L.q * a ≤ 1 → L.r * c ≤ 1 →
        0 ≤ L.h a c (-1) 6 ∧ L.h a c (-1) 3 ≤ L.h a c (-1) 5 := by
      intro a c a0 c0 w1 w2 aq cr
      set α := L.d1 / Δ with hα
      set β := L.d2 / Δ with hβ
      have α0 : 0 < α := div_pos d10 Δ0
      have β0 : 0 < β := div_pos d20 Δ0
      have α1 : α ≤ 1 := by rw [hα, div_le_one Δ0]; linarith
      have rβ : β < 1 / L.r := by
        rw [hβ, div_lt_div_iff₀ Δ0 r0]; linear_combination rk
      have s1 : α = L.d1 * (α + β - 1) := by
        rw [hα, hβ]; have := Δ0.ne'; field_simp; rw [hΔ]; ring
      have s2 : β = L.d2 * (α + β - 1) := by
        rw [hα, hβ]; have := Δ0.ne'; field_simp; rw [hΔ]; ring
      set η := (1 / L.r - β) / 2 with hη
      have η0 : 0 < η := by rw [hη]; linarith
      set δ := min (L.d1 * η) ((1 / L.q - 1) / 2) with hδ
      have iq : 1 < 1 / L.q := by rw [lt_div_iff₀ q0]; linarith [T.q1]
      have δ0 : 0 < δ := lt_min (mul_pos d10 η0) (by linarith)
      have δa : δ ≤ L.d1 * η := min_le_left _ _
      have δb : δ ≤ (1 / L.q - 1) / 2 := min_le_right _ _
      set a2 := α + δ with ha2
      set c4 := β + η with hc4
      have a2q : L.q * a2 < 1 := by
        have : a2 < 1 / L.q := by rw [ha2]; linarith
        rw [mul_comm]; exact (lt_div_iff₀ q0).1 this
      have c4r : L.r * c4 < 1 := by
        have : c4 < 1 / L.r := by rw [hc4, hη]; linarith
        rw [mul_comm]; exact (lt_div_iff₀ r0).1 this
      have a20 : 0 < a2 := by rw [ha2]; linarith
      have c40 : 0 < c4 := by rw [hc4]; linarith
      have i1 : a2 < L.d1 * (a2 + c4 - 1) := by
        have e : L.d1 * (a2 + c4 - 1) - a2 = L.d1 * η - δ * (1 - L.d1) := by
          rw [ha2, hc4]; linear_combination -s1
        have : δ * (1 - L.d1) < L.d1 * η := by
          have := mul_lt_of_lt_one_right δ0 (show 1 - L.d1 < 1 by linarith)
          linarith
        linarith
      have i2 : c4 < L.d2 * (a2 + c4 - 1) := by
        have e : L.d2 * (a2 + c4 - 1) - c4 = L.d2 * δ + (L.d2 - 1) * η := by
          rw [ha2, hc4]; linear_combination -s2
        have := mul_pos d20 δ0
        have := mul_nonneg (sub_nonneg.2 d21) η0.le
        linarith
      have inner : Minimality.HubQuad.Cell d b 1 2 3 a2 c4 := by
        refine ⟨a20, c40, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← a1]; exact i1
        · rw [← a4]; exact i2
        · rw [← a3, ← a1, e13]
          have := mul_lt_mul_of_pos_right a2q d10
          linear_combination this
        · rw [← a6, ← a4, e23]
          have := mul_lt_mul_of_pos_right c4r d20
          linear_combination this
        · rw [← a7, ← a8]
          have : L.t * a2 < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right T.tq.le a20.le) a2q
          have := mul_lt_mul_of_pos_right this b310
          rw [e31]; linear_combination this
        · rw [← a7, ← a9]
          have : L.η * c4 < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right T.hr.le c40.le) c4r
          have := mul_lt_mul_of_pos_right this b320
          rw [e32]; linear_combination this
      have k := Minimality.HubQuad.hub_quad_closed Tn hN (a := a) (c := c) inner a0 c0 (by rw [← a1]; exact w1) (by rw [← a4]; exact w2)
        (by
          rw [← a3, ← a1, e13]
          have := mul_le_mul_of_nonneg_right aq d10.le
          linear_combination this)
        (by
          rw [← a6, ← a4, e23]
          have := mul_le_mul_of_nonneg_right cr d20.le
          linear_combination this)
        (by
          rw [← a7, ← a8, e31]
          have : L.t * a ≤ 1 := (mul_le_mul_of_nonneg_right T.tq.le a0).trans aq
          have := mul_le_mul_of_nonneg_right this b310.le
          linear_combination this)
        (by
          rw [← a7, ← a9, e32]
          have : L.η * c ≤ 1 := (mul_le_mul_of_nonneg_right T.hr.le c0).trans cr
          have := mul_le_mul_of_nonneg_right this b320.le
          linear_combination this)
      have e : Minimality.HubQuad.vw x 1 2 3 a c = U x a c (-1) := by simp only [Minimality.HubQuad.vw, U]; module
      have flip : ∀ i, ⟪x i - x 0, U x a c (-1)⟫ = L.h a c (-1) i := fun _ => by rw [real_inner_comm, M.height]
      rw [e] at k
      simp only [flip] at k
      exact ⟨k.2.1, k.2.2.1⟩
    -- the row of the cap `6` where both sloping bounds are equalities
    have r6 : 0 ≤ L.dot L.uM (L.d1, L.d2, -Δ) := by
      have s1 : L.d1 / Δ = L.d1 * (L.d1 / Δ + L.d2 / Δ - 1) := by
        have := Δ0.ne'; field_simp; rw [hΔ]; ring
      have s2 : L.d2 / Δ = L.d2 * (L.d1 / Δ + L.d2 / Δ - 1) := by
        have := Δ0.ne'; field_simp; rw [hΔ]; ring
      have α1 : L.d1 / Δ ≤ 1 := by rw [div_le_one Δ0]; linarith
      have k := (hub (L.d1 / Δ) (L.d2 / Δ) (div_pos d10 Δ0).le (div_pos d20 Δ0).le s1.le s2.le
        ((mul_le_of_le_one_right q0.le α1).trans T.q1.le) (by
          rw [mul_div_assoc', div_le_one Δ0]; exact rk.le)).1
      rw [h_six P] at k
      have := mul_nonneg (mul_nonneg k P.mu.le) Δ0.le
      rw [div_mul_cancel₀ _ P.mu.ne'] at this
      have e : L.dot L.uM (L.d1 / Δ, L.d2 / Δ, -1) * Δ = L.dot L.uM (L.d1, L.d2, -Δ) := by
        have := Δ0.ne'
        simp only [Letters.dot]; field_simp
      linarith
    simp only [Letters.dot, Letters.uM] at r6
    refine ⟨?_, ?_, fun hz => ?_⟩
    · have i := mul_nonneg d10.le (sub_nonneg.2 K)
      rw [hΔ] at r6
      linear_combination r6 + i
    -- the view through the hub with the largest first number
    · set Q := max L.q (u * L.r / (1 - L.r)) with hQ
      have Q0 : 0 < Q := q0.trans_le (le_max_left _ _)
      have k0 : 0 < 1 - L.r := by linarith [T.r1]
      have uQ : u * L.r ≤ Q * (1 - L.r) := (div_le_iff₀ k0).1 (le_max_right _ _)
      have QΔ : Q * L.d1 ≤ Δ := by
        rw [← le_div_iff₀ d10, hQ]
        refine max_le ?_ ?_
        · rw [le_div_iff₀ d10]
          have := mul_le_of_le_one_left d10.le T.q1.le
          linarith
        · rw [div_le_div_iff₀ k0 d10]
          have e : u * L.r * L.d1 = (1 - L.d1) * L.r := by rw [← ud]; ring
          rw [e, hΔ]
          linear_combination wall.le
      have a0 : 0 ≤ 1 / Q := (div_pos one_pos Q0).le
      have c0 : 0 ≤ 1 + u / Q := add_nonneg zero_le_one (div_nonneg u0 Q0.le)
      have s1 : 1 / Q = L.d1 * (1 / Q + (1 + u / Q) - 1) := by
        have := Q0.ne'
        field_simp
        linear_combination -ud
      have w2 : 1 + u / Q ≤ L.d2 * (1 / Q + (1 + u / Q) - 1) := by
        have e : L.d2 * (1 / Q + (1 + u / Q) - 1) = L.d2 * (1 + u) / Q := by
          have := Q0.ne'
          field_simp
          ring
        have e' : 1 + u / Q = (Q + u) / Q := by
          have := Q0.ne'
          field_simp
        rw [e, e', div_le_div_iff_of_pos_right Q0]
        refine le_of_mul_le_mul_right ?_ d10
        have e1 : (Q + u) * L.d1 = Q * L.d1 + (1 - L.d1) := by linear_combination ud
        have e2 : L.d2 * (1 + u) * L.d1 = L.d2 := by linear_combination L.d2 * ud
        rw [e1, e2]; linarith
      have aq : L.q * (1 / Q) ≤ 1 := by
        rw [mul_one_div, div_le_one Q0]; exact le_max_left _ _
      have cr : L.r * (1 + u / Q) ≤ 1 := by
        have e : L.r * (1 + u / Q) = (L.r * Q + u * L.r) / Q := by
          have := Q0.ne'
          field_simp
        rw [e, div_le_one Q0]
        linear_combination uQ
      have k := (hub (1 / Q) (1 + u / Q) a0 c0 s1.le w2 aq cr).2
      rw [h_three, h_five P, le_div_iff₀ P.lam, mul_comm] at k
      have elam : L.lam = L.p + L.q + u := by
        have := d10.ne'
        rw [hu]
        unfold Letters.lam Letters.D1 Letters.p Letters.q
        field_simp
        ring
      have i := mul_le_mul_of_nonneg_left k Q0.le
      have l : Q * (L.lam * L.dot vw (1 / Q, 1 + u / Q, -1)) = (L.p + L.q + u) * (L.g13 + (Q + u) * L.g23 - Q * L.g33) := by
        rw [elam]
        have := Q0.ne'
        simp only [Letters.dot, vw]; field_simp; ring
      have r' : Q * L.dot L.uL (1 / Q, 1 + u / Q, -1) = -(L.g11 + (Q + u) * L.g12 - Q * L.g13) +
          L.p * (L.g12 + (Q + u) * L.g22 - Q * L.g23) + L.q * (L.g13 + (Q + u) * L.g23 - Q * L.g33) := by
        have := Q0.ne'
        simp only [Letters.dot, Letters.uL]; field_simp; ring
      rw [l, r'] at i
      have σ := rCL
      simp only [Letters.dot, Letters.uL, vy] at σ
      have j2 := mul_le_mul_of_nonneg_left i (sq_nonneg L.d1)
      have j3 := mul_nonneg (mul_nonneg (sq_nonneg L.d1) (add_nonneg Q0.le u0)) σ
      have eu : u = (1 - L.d1) / L.d1 := hu
      have eA : coefA L.d1 L.p L.q L.r = L.d1 ^ 2 * Q * (L.p + L.q) + L.d1 * (1 - L.d1) * (Q + L.q) + (1 - L.d1) ^ 2 := by
        rw [hQ, eu]; rfl
      rw [eA]
      have ed : L.d1 = 1 / (1 + u) := by
        rw [eq_div_iff (by linarith)]; linear_combination ud
      clear_value u Q
      rw [ed] at j2 j3 ⊢
      have h1u : (1 + u) ≠ 0 := by positivity
      field_simp at j2 j3 ⊢
      linear_combination j2 + j3
    -- the further view
    · have key : 0 ≤ (1 / L.d2) * ((L.d1 * (L.g11 - L.s * L.g12 + L.s * L.r * L.g13) +
          L.d2 * (L.g12 - L.s * L.g22 + L.s * L.r * L.g23)) + -Δ * (L.g13 - L.s * L.g23 + L.s * L.r * L.g33)) :=
        mul_nonneg (div_pos one_pos d20).le (by linear_combination r6)
      have i := mul_nonneg (div_nonneg (sub_nonneg.2 wall.le) d20.le) (sub_nonneg.2 K)
      have ez' : L.s / L.d2 / L.s = 1 / L.d2 := by
        have := T.s0.ne'
        field_simp
      rw [ez']
      have e : (L.g12 - L.g13 - L.s * (L.g22 - 2 * L.g23 + L.g33) + L.s * (1 - L.r) * (L.g33 - L.g23)) -
            (1 - L.r) * (L.g11 - L.g13 - L.s * (L.g12 - L.g13) - L.s * (L.g33 - L.g23 + (1 - L.r) * (L.g13 - L.g33))) +
            1 / L.d2 * ((1 - L.s * (1 - L.r)) * L.g11 - L.s * (L.g12 - L.g13 - (1 - L.r) * (L.g11 - L.g13))) =
          1 / L.d2 * ((L.d1 * (L.g11 - L.s * L.g12 + L.s * L.r * L.g13) +
              L.d2 * (L.g12 - L.s * L.g22 + L.s * L.r * L.g23)) + -Δ * (L.g13 - L.s * L.g23 + L.s * L.r * L.g33)) +
            (L.d2 * (1 - L.r) - (1 - L.d1)) / L.d2 *
              (L.s * (L.g33 - L.g23 + (1 - L.r) * (L.g13 - L.g33)) - (L.g11 - L.g13 - L.s * (L.g12 - L.g13))) := by
        have := d20.ne'
        rw [hΔ]; field_simp; ring
      rw [e]
      exact add_nonneg key i

theorem tricappedWithSmallFirstNumberThatIsNotLocallyRupertSatisfiesTheRows :
    TricappedWithSmallFirstNumberThatIsNotLocallyRupertSatisfiesTheRows := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1 c2 c3 h12 h13 h23 hN
  exact (capSmall_rows x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1 c2 c3 h12 h13 h23 hN).2.2

theorem tricappedWithSmallFirstNumberAndRowsWithoutSolutionIsLocallyRupert :
    TricappedWithSmallFirstNumberAndRowsWithoutSolutionIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1 c2 c3 h12 h13 h23 hr
  by_contra hN
  exact hr _ _ _ _ _ _ (tricappedWithSmallFirstNumberThatIsNotLocallyRupertSatisfiesTheRows x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂
    hS n1 n2 n3 c1 c2 c3 h12 h13 h23 hN)

theorem tricappedWithSmallFirstNumberAndLargeSecondNumberIsLocallyRupert :
    TricappedWithSmallFirstNumberAndLargeSecondNumberIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1 c2 c3 h12 h13 h23 hw ht
  by_contra hN
  obtain ⟨N, z0, R⟩ := capSmall_rows x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1 c2 c3 h12 h13 h23 hN
  obtain ⟨pq, T0, f0, rA, rE, rC, rD, rCL, rK, rB, rFL, h7, h1, k⟩ := R
  have I := Ineqs.mk f0 rA rE rC rD rCL rK rB
  obtain ⟨h5, hJ, -⟩ := k hw
  exact ht (hubViewTest_of N I (by linarith) h5 hJ)

/-- **The bound of `d₂` without the view through the hub.** The solid is as in
`TricappedWithSmallFirstNumberAndLargeSecondNumberIsLocallyRupert`. If `CapSmallPlainBoundTest` fails, then the solid is locally Rupert. -/
theorem tricappedWithSmallFirstNumberAndVeryLargeSecondNumberIsLocallyRupert (x : Fin 7 → ℝ³)
    (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ) (hS : Solid x)
    (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃)
    (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c1 : d₁ ≤ 1) (c2 : 1 ≤ d₂) (c3 : 1 ≤ d₃) (h12 : b₁₂ < d₁) (h13 : b₁₃ < d₁)
    (h23 : b₂₃ < d₂) (hw : 1 - d₁ < d₂ * (1 - b₂₃ / d₂)) (ht : ¬ CapSmallPlainBoundTest d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨N, z0, R⟩ := capSmall_rows x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1 c2 c3 h12 h13 h23 hN
  obtain ⟨pq, T0, f0, rA, rE, rC, rD, rCL, rK, rB, rFL, h7, h1, k⟩ := R
  have I := Ineqs.mk f0 rA rE rC rD rCL rK rB
  obtain ⟨h5, -, -⟩ := k hw
  exact ht (plainBoundTest_of N I h5 h7)

theorem tricappedWithSmallFirstNumberAndFailedPlainTestIsLocallyRupert :
    TricappedWithSmallFirstNumberAndFailedPlainTestIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1 c2 c3 h12 h13 h23 ht
  by_contra hN
  obtain ⟨N, z0, R⟩ := capSmall_rows x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1.le c2 c3 h12 h13 h23 hN
  obtain ⟨pq, T0, f0, rA, rE, rC, rD, rCL, rK, rB, rFL, h7, h1, k⟩ := R
  have I := Ineqs.mk f0 rA rE rC rD rCL rK rB
  exact ht (plainTests_of N I z0 T0 rFL h7 (h1 c1))

theorem tricappedWithSmallFirstNumberAndFailedHubTestIsLocallyRupert :
    TricappedWithSmallFirstNumberAndFailedHubTestIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1 c2 c3 h12 h13 h23 hw ht
  by_contra hN
  obtain ⟨N, z0, R⟩ := capSmall_rows x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c1.le c2 c3 h12 h13 h23 hN
  obtain ⟨pq, T0, f0, rA, rE, rC, rD, rCL, rK, rB, rFL, h7, h1, k⟩ := R
  have I := Ineqs.mk f0 rA rE rC rD rCL rK rB
  obtain ⟨-, hJ, rF⟩ := k hw
  exact ht (hubTests_of N I z0 T0 rFL h7 (h1 c1) hJ rF)

/-! Examples: the conditions on the numbers hold (with `b_ij b_ji > d_i d_j`, which every such solid has), and the test fails. -/

example : (1 : ℝ) / 2 * 100 < 3 / 8 * 200 ∧ (1 : ℝ) / 2 * 2 < 61 / 200 * (10 / 3) ∧ (100 : ℝ) * 2 < 60 * 5 ∧
    1 - 1 / 2 < (100 : ℝ) * (1 - 60 / 100) ∧ ¬ CapSmallHubViewTest (1 / 2) (3 / 8) (61 / 200) 100 200 60 2 (10 / 3) 5 ∧
    ¬ CapSmallPlainBoundTest 100 200 60 2 (10 / 3) 5 := by
  unfold CapSmallHubViewTest CapSmallPlainBoundTest HubViewTest PlainBoundTest coefA ratioF ratioV1
  norm_num [min_def, max_def]

example : (1 : ℝ) / 2 * 2 < 3 / 8 * 4 ∧ (1 : ℝ) / 2 * 10 < 61 / 200 * (50 / 3) ∧ (2 : ℝ) * 10 < 6 / 5 * 25 ∧
    1 - 1 / 2 < (2 : ℝ) * (1 - 6 / 5 / 2) ∧ ¬ CapSmallPlainTests (1 / 2) (3 / 8) (61 / 200) 2 4 (6 / 5) 10 (50 / 3) 25 ∧
    ¬ CapSmallHubTests (1 / 2) (3 / 8) (61 / 200) 2 4 (6 / 5) 10 (50 / 3) 25 := by
  unfold CapSmallPlainTests CapSmallHubTests PlainTests HubTests RatioTest CapsTest boundW boundJ coefA ratioY ratioF ratioV1
  norm_num [min_def, max_def]

/-! For the numbers of the first example the rows have no solution. -/
example (x y U f B T : ℝ) : ¬ CapSmallRows (1 / 2) (3 / 8) (61 / 200) 100 200 60 2 (10 / 3) 5 x y U f B T := by
  intro R
  obtain ⟨-, -, f0, rA, rE, rC, rD, rCL, rK, rB, -, -, -, k⟩ := R
  have N : Numbers (1 / 2) (100 / 200) (3 / 8 / (1 / 2)) (61 / 200 / (1 / 2)) (60 / 100) (2 / 5) (2 / 5 / (2 / (10 / 3)))
      (2 / 5 / 2) := by
    constructor <;> norm_num
  obtain ⟨h5, hJ, -⟩ := k (by norm_num)
  have t := hubViewTest_of N (Ineqs.mk f0 rA rE rC rD rCL rK rB) (by norm_num) h5 hJ
  revert t
  unfold HubViewTest coefA ratioF ratioV1
  norm_num [min_def, max_def]

end MinimalityExtra
