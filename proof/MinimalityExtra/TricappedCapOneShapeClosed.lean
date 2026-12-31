module

public import MinimalityExtra.TricappedCapDirectionRows
public import MinimalityExtra.LinearMotion
public import MinimalityExtra.PathInTheBasePlane
public import MinimalityExtra.TricappedCapOneShapeAlgebra

/-!
# Shape tests for a tricapped tetrahedron with one parallel outer face and no close outer face

The outer face at the cap `5` is parallel to a hub edge (`d₁ = 1`). If the solid is not locally Rupert, then its shape passes three tests
(`CapOneShapeTests`), whatever its lengths and angles.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.TricappedRows

namespace MinimalityExtra

/-- The two statements in one: a solid which is not locally Rupert passes the tests. -/
theorem capOne_tests_of_not_locallyRupert (x : Fin 7 → ℝ³) (b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ) (hS : Solid x)
    (n1 : IsCapWithNumbers x 1 2 3 5 1 b₁₂ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃)
    (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c2 : 1 ≤ d₂) (c3 : 1 < d₃) (h12 : b₁₂ < 1) (h13 : b₁₃ < 1) (h23 : b₂₃ < d₂)
    (hN : ¬ IsLocallyRupert (univ.image x)) :
    CapOneShapeTests 1 b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ ∧
      (d₃ / b₃₂ / (d₃ / b₃₁) + (1 - d₃ / b₃₂)) * (d₂ / b₂₁ / d₂) < (1 - d₂ / b₂₁ * (1 - b₂₃ / d₂)) * (d₃ / b₃₂ / d₃) := by
  obtain ⟨L, hL⟩ : ∃ L : Letters, L = ⟨1, b₁₂, b₁₃, d₂, b₂₁, b₂₃, d₃, b₃₁, b₃₂, ⟪x 1 - x 0, x 1 - x 0⟫, ⟪x 2 - x 0, x 2 - x 0⟫,
      ⟪x 3 - x 0, x 3 - x 0⟫, ⟪x 1 - x 0, x 2 - x 0⟫, ⟪x 1 - x 0, x 3 - x 0⟫, ⟪x 2 - x 0, x 3 - x 0⟫⟩ := ⟨_, rfl⟩
  have M : Model x L := by
    subst hL; exact ⟨hS.injective, hS, n1, n2, n3, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e1 : L.d1 = 1 := by rw [hL]
  have e2 : L.d2 = d₂ := by rw [hL]
  have e3 : L.d3 = d₃ := by rw [hL]
  have es : L.s = d₂ / b₂₁ := by rw [hL]; rfl
  have et : L.t = d₃ / b₃₁ := by rw [hL]; rfl
  have eh : L.η = d₃ / b₃₂ := by rw [hL]; rfl
  have ep : L.p = b₁₂ / 1 := by rw [hL]; rfl
  have eq : L.q = b₁₃ / 1 := by rw [hL]; rfl
  have er : L.r = b₂₃ / d₂ := by rw [hL]; rfl
  -- it suffices to use the shape and the rows
  have key : (Shape L → Gram L → Rows30 L → False) → False := fun k => by
    refine hN (isLocallyRupert_of_shape k M ?_ ?_ ?_ ?_ ?_ ?_) <;> subst hL
    exacts [le_rfl, c2, c3, h12, h13, h23]
  by_contra bad
  refine key fun S _ R => bad ?_
  unfold CapOneShapeTests
  dsimp only
  rw [← es, ← et, ← eh, ← ep, ← eq, ← er, ← e2, ← e3]
  have P := S.pos
  have T := S.ratios
  have h0 := T.h0
  have r0 : 0 < L.r := h0.trans T.hr
  have q0 : 0 < L.q := T.t0.trans T.tq
  have d20 := P.d2
  have d30 := P.d3
  have b320 := P.b32
  have eP : L.p = L.b12 := by rw [Letters.p, e1, div_one]
  have eQ : L.q = L.b13 := by rw [Letters.q, e1, div_one]
  have e23 : L.b23 = L.r * L.d2 := by
    unfold Letters.r; rw [div_mul_cancel₀ _ d20.ne']
  have e31 : L.d3 = L.t * L.b31 := by
    unfold Letters.t; rw [div_mul_cancel₀ _ P.b31.ne']
  have e32 : L.d3 = L.η * L.b32 := by
    unfold Letters.η; rw [div_mul_cancel₀ _ b320.ne']
  have elam : L.lam = L.p + L.q := by
    rw [eP, eQ, Letters.lam, Letters.D1, e1]; ring
  have pq : 1 < L.p + L.q := by
    have := S.D1
    unfold Letters.D1 at this
    rw [eP, eQ]; linarith
  -- views through the hub, on the closure of the range
  have ic : ∀ π : Equiv.Perm (Fin 7), univ.image (x ∘ π) = univ.image x := fun π => by
    rw [← Finset.image_image, Finset.image_univ_equiv]
  have hub : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → a ≤ a + c - 1 → c ≤ L.d2 * (a + c - 1) → L.q * a ≤ 1 → L.r * c ≤ 1 →
      0 ≤ L.h a c (-1) 6 ∧ L.h a c (-1) 3 ≤ L.h a c (-1) 5 := by
    intro a c a0 c0 w1 w2 aq cr
    obtain ⟨a2, a2l, a2q⟩ : ∃ a2 : ℝ, 1 < a2 ∧ L.q * a2 < 1 := by
      have : 1 < 1 / L.q := by rw [lt_div_iff₀ q0]; linarith [T.q1]
      obtain ⟨y, y1, y2⟩ := exists_between this
      exact ⟨y, y1, by rw [mul_comm]; exact (lt_div_iff₀ q0).1 y2⟩
    obtain ⟨c4, c4l, c4r⟩ : ∃ c4 : ℝ, 1 < c4 ∧ L.r * c4 < 1 := by
      have : 1 < 1 / L.r := by rw [lt_div_iff₀ r0]; linarith [T.r1]
      obtain ⟨y, y1, y2⟩ := exists_between this
      exact ⟨y, y1, by rw [mul_comm]; exact (lt_div_iff₀ r0).1 y2⟩
    obtain ⟨d, b, H, ⟨a1, a12, a13⟩, ⟨a4, a21, a23⟩, a7, a31, a32⟩ := M.tent
    have inner : Minimality.HubQuad.Cell d b 1 2 3 a2 c4 := by
      refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← a1, e1]; linarith
      · rw [← a4]
        have := le_mul_of_one_le_left (show 0 ≤ a2 + c4 - 1 by linarith) S.d2
        linarith
      · rw [← a13, ← a1, ← eQ, e1]; exact a2q
      · rw [← a23, ← a4, e23]
        have := mul_lt_mul_of_pos_right c4r d20
        linear_combination this
      · rw [← a7, ← a31]
        have : L.t * a2 < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right T.tq.le (by linarith)) a2q
        have := mul_lt_mul_of_pos_right this P.b31
        rw [e31]; linear_combination this
      · rw [← a7, ← a32]
        have : L.η * c4 < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right T.hr.le (by linarith)) c4r
        have := mul_lt_mul_of_pos_right this b320
        rw [e32]; linear_combination this
    have k := Minimality.HubQuad.hub_quad_closed H hN (a := a) (c := c) inner a0 c0 (by rw [← a1, e1]; linarith) (by rw [← a4]; exact w2)
      (by rw [← a13, ← a1, ← eQ, e1]; exact aq)
      (by rw [← a23, ← a4, e23]; have := mul_le_mul_of_nonneg_right cr d20.le; linear_combination this)
      (by
        rw [← a7, ← a31, e31]
        have : L.t * a ≤ 1 := (mul_le_mul_of_nonneg_right T.tq.le a0).trans aq
        have := mul_le_mul_of_nonneg_right this P.b31.le
        linear_combination this)
      (by
        rw [← a7, ← a32, e32]
        have : L.η * c ≤ 1 := (mul_le_mul_of_nonneg_right T.hr.le c0).trans cr
        have := mul_le_mul_of_nonneg_right this b320.le
        linear_combination this)
    have e : Minimality.HubQuad.vw x 1 2 3 a c = U x a c (-1) := by simp only [Minimality.HubQuad.vw, U]; module
    have flip : ∀ i, ⟪x i - x 0, U x a c (-1)⟫ = L.h a c (-1) i := fun _ => by rw [real_inner_comm, M.height]
    rw [e] at k
    simp only [flip] at k
    exact ⟨k.2.1, k.2.2.1⟩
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
      have α1 : α ≤ 1 := by rw [hα]; linarith
      have c1 : L.d2 * (1 - α - β) < 1 := by
        have e : 1 - α - β = θ * ε := by rw [hα]; ring
        rw [e]; linarith [mul_le_mul_of_nonneg_left θε d20.le]
      have c2 : L.b12 * α < L.d1 := lt_of_le_of_lt (mul_le_of_le_one_right S.b120.le α1) S.h12
      have c3 : L.d3 < L.b32 * β := by
        have := (div_lt_iff₀ b320).1 hb1
        linarith
      have c4 : L.d2 * α < L.b21 := lt_of_le_of_lt (mul_le_of_le_one_right d20.le α1) S.h21
      have c5 : L.d2 * β < L.b23 := by
        rw [e23]
        have := mul_lt_mul_of_pos_left br d20
        linear_combination this
      have k := R.p123.quad α β α0 (h0.trans hb1) (by rw [hα]; linarith) c1 c2 c3 c4 c5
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
  -- the rows
  have rA := (quadW S R le_rfl T.sp.le).1
  have rC := (quadW S R T.sp.le le_rfl).2.1
  have rCL : 0 ≤ L.dot L.uL vy := by
    have k := R.p132.capAgainstBase (show L.d3 ≤ L.b32 from S.h32.le)
    rw [h_swap, show perm132 5 = 5 by decide, h_five P] at k
    have := mul_nonneg k P.lam.le
    rwa [div_mul_cancel₀ _ P.lam.ne'] at this
  have rK : 0 ≤ L.dot L.uM (-1, 0, 1) := by
    have k := (rows M.rot (by rw [ic]; exact hN)).capAgainstBase (show L.d3 ≤ L.b31 from S.h31.le)
    rw [h_rot, show perm231 5 = 6 by decide, h_six P] at k
    have := mul_nonneg k P.mu.le
    rwa [div_mul_cancel₀ _ P.mu.ne'] at this
  have iq : 1 < 1 / L.q := by rw [lt_div_iff₀ q0]; linarith [T.q1]
  have qq : L.q * (1 / L.q) = 1 := mul_one_div_cancel q0.ne'
  have rr : L.r * (1 / L.r) = 1 := mul_one_div_cancel r0.ne'
  have ir : 1 < 1 / L.r := by rw [lt_div_iff₀ r0]; linarith [T.r1]
  have rJ : L.lam * L.dot vw (1 / L.q, 1, -1) ≤ L.dot L.uL (1 / L.q, 1, -1) := by
    have k := (hub (1 / L.q) 1 (by positivity) zero_le_one (by linarith)
      (by
        have := le_mul_of_one_le_left (show (0 : ℝ) ≤ 1 / L.q + 1 - 1 by linarith) S.d2
        linarith)
      qq.le (by rw [mul_one]; exact T.r1.le)).2
    rw [h_three, h_five P, le_div_iff₀ P.lam, mul_comm] at k
    exact k
  have rF : L.s * (1 - L.r) < L.s / L.d2 → 0 ≤ L.dot L.uM ((L.r - 1 + 1 / L.d2) / L.r, 1 / L.r, -1) := by
    intro hz
    have e : 1 - L.r < 1 / L.d2 := by
      rw [div_eq_mul_one_div] at hz
      exact lt_of_mul_lt_mul_left hz T.s0.le
    have a0 : 0 ≤ (L.r - 1 + 1 / L.d2) / L.r := div_nonneg (by linarith) r0.le
    have a1 : (L.r - 1 + 1 / L.d2) / L.r ≤ 1 := by
      rw [div_le_one r0]
      have : 1 / L.d2 ≤ 1 := (div_le_one d20).2 S.d2
      linarith
    have sum : L.d2 * ((L.r - 1 + 1 / L.d2) / L.r + 1 / L.r - 1) = 1 / L.r := by
      have := d20.ne'
      have := r0.ne'
      field_simp
      ring
    have k := (hub _ (1 / L.r) a0 (by positivity) (by linarith) sum.ge
      ((mul_le_of_le_one_right q0.le a1).trans T.q1.le) rr.le).1
    rw [h_six P] at k
    have := mul_nonneg k P.mu.le
    rwa [div_mul_cancel₀ _ P.mu.ne'] at this
  -- the two caps in the other order
  have rFL : L.dot L.uW (1, 0, 0) / L.om ≤ L.dot L.uM (1, 0, 0) / L.mu := by
    have k : ⟪x 1 - x 0, x 4⟫ ≤ ⟪x 1 - x 0, x 6⟫ := by
      by_contra hc
      have N := M.rot
      refine hN ?_
      rw [← ic perm231]
      refine tricappedWithCapsInTheOtherOrderIsLocallyRupert (x ∘ perm231) _ _ _ _ _ _ _ _ _ N.solid N.k1 N.k2 N.k3 ?_ ?_
        (Or.inr ?_) (not_le.1 hc)
      · exact S.h23.le
      · exact e1.le
      · exact S.h23
    have u : U x 1 0 0 = x 1 - x 0 := by simp [U]
    rw [← h_four P, ← h_six P, ← M.height, ← M.height, u, inner_sub_right, inner_sub_right]
    linarith
  -- the corner `3` against the corner `2`
  have f0 : ⟪x 2 - x 0, x 3 - x 0⟫ < ⟪x 3 - x 0, x 3 - x 0⟫ := by
    obtain ⟨d, b, H, ⟨-, -, -⟩, ⟨a4, a21, -⟩, a7, -, a32⟩ := M.tent
    exact Minimality.PathInTheBasePlane.acute_base H M.inj hN (by rw [← a4, ← a21]; exact S.h21) (by rw [← a7, ← a32]; exact S.h32)
  have aa : 0 < ⟪(x 1 - x 0) - (x 3 - x 0), (x 1 - x 0) - (x 3 - x 0)⟫ := by
    refine real_inner_self_pos.2 fun h => ?_
    have : x 1 = x 3 := by
      rw [sub_sub_sub_cancel_right, sub_eq_zero] at h; exact h
    exact absurd (M.inj this) (by decide)
  rw [real_inner_sub_sub_self, ← M.g11, ← M.g13, ← M.g33] at aa
  rw [← M.g23, ← M.g33] at f0
  have T0 : 0 ≤ L.g11 := by rw [M.g11]; exact real_inner_self_nonneg
  -- `B2`
  have rB : (L.b32 - L.d3) * (L.g11 - L.g13) ≤ (L.b32 - L.b12) * (L.g12 - L.g13) := by
    have k := (levelsInTheBasePlaneOfTricappedNoperts x _ _ _ _ _ _ _ _ _ M.solid M.k1 M.k2 M.k3 S.h12.le S.h13.le S.h23.le hN).1
      (by rw [e1]; have := S.h12; rw [e1] at this; linarith [S.d3]) (by rw [e1]; linarith [S.h32])
    dsimp only at k
    rw [← M.g11, ← M.g12, ← M.g13, e1] at k
    linear_combination k
  -- the numbers
  have eH : L.η / L.t * L.k = 1 := by
    have := P.b31.ne'
    have := b320.ne'
    have := d30.ne'
    unfold Letters.η Letters.t Letters.k; field_simp
  have eHt : L.η / L.t * L.t = L.η := div_mul_cancel₀ _ T.t0.ne'
  have ej : L.η / L.d3 * L.b32 = 1 := by
    have := b320.ne'
    have := d30.ne'
    unfold Letters.η; field_simp
  have emu : L.mu = 1 - L.s * (1 - L.r) + L.s / L.d2 := by rw [mu_eq P, Letters.c]; ring
  have eom : L.η / L.t * L.om = L.η / L.t + (1 - L.η) + L.η / L.d3 := by
    rw [om_eq P, Letters.K]
    linear_combination eH - eHt + (L.d3)⁻¹ * eHt
  have H0 : 0 ≤ L.η / L.t := (div_pos h0 T.t0).le
  have j0 : 0 ≤ L.η / L.d3 := (div_pos h0 d30).le
  have jh : L.η / L.d3 ≤ L.η := div_le_self h0.le S.d3.le
  have z0 : 0 ≤ L.s / L.d2 := (div_pos T.s0 d20).le
  refine Minimality.CapOne.tests_of_inequalities (x := L.g11 - L.g13) (y := L.g12 - L.g13) (U := L.g13 - L.g33) (f := L.g33 - L.g23)
    (B := L.g22 - 2 * L.g23 + L.g33) (T := L.g11) T.s0 T.sp T.p1 q0 pq h0.le T.hr T.r1 H0 j0 jh z0 (by linarith) T0 (by linarith)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Letters.dot, vw] at rA
    linear_combination rA
  · have i := mul_le_mul_of_nonneg_left rB (div_pos one_pos b320).le
    have e : 1 / L.b32 * (L.b32 - L.d3) = 1 - L.η := by
      have := b320.ne'
      unfold Letters.η; field_simp
    have e' : 1 / L.b32 * (L.b32 - L.b12) = 1 - L.p * (L.η / L.d3) := by
      have := b320.ne'
      have := d30.ne'
      rw [eP]; unfold Letters.η; field_simp
    rwa [← mul_assoc, ← mul_assoc, e, e'] at i
  · have i := mul_nonneg H0 rC
    simp only [Letters.dot, Letters.uW] at i
    linear_combination i + (L.g12 - L.p * L.g22 - (1 - L.p) * L.g23) * eH -
      (L.g13 - L.p * L.g23 - (1 - L.p) * L.g33) * eHt
  · simp only [Letters.dot, Letters.uL] at quadR
    linear_combination quadR
  · simp only [Letters.dot, Letters.uL, vy] at rCL
    linear_combination rCL
  · have i := mul_le_mul_of_nonneg_left rJ q0.le
    have l : L.q * (L.lam * L.dot vw (1 / L.q, 1, -1)) =
        (L.p + L.q) * (L.g13 + L.q * L.g23 - L.q * L.g33) := by
      rw [elam]
      have := q0.ne'
      simp only [Letters.dot, vw]; field_simp; ring
    have r' : L.q * L.dot L.uL (1 / L.q, 1, -1) =
        -(L.g11 + L.q * L.g12 - L.q * L.g13) + L.p * (L.g12 + L.q * L.g22 - L.q * L.g23) +
          L.q * (L.g13 + L.q * L.g23 - L.q * L.g33) := by
      have := q0.ne'
      simp only [Letters.dot, Letters.uL]; field_simp; ring
    rw [l, r'] at i
    linear_combination i
  · simp only [Letters.dot, Letters.uM] at rK
    linear_combination rK
  · have i := (div_le_div_iff₀ P.om P.mu).1 rFL
    have i' := mul_le_mul_of_nonneg_left i H0
    have l : L.η / L.t * L.dot L.uW (1, 0, 0) =
        (L.η / L.t + (1 - L.η)) * L.g11 + (L.g12 - L.g13) - (1 - L.η) * (L.g11 - L.g13) := by
      simp only [Letters.dot, Letters.uW]
      linear_combination L.g12 * eH - L.g13 * eHt
    have r' : L.dot L.uM (1, 0, 0) = (1 - L.s * (1 - L.r)) * L.g11 - L.s * (L.g12 - L.g13 - (1 - L.r) * (L.g11 - L.g13)) := by
      simp only [Letters.dot, Letters.uM]; ring
    rw [← emu, ← eom, ← l, ← r']
    linear_combination i'
  · intro hz
    have i := mul_nonneg r0.le (rF hz)
    have e : L.r * L.dot L.uM ((L.r - 1 + 1 / L.d2) / L.r, 1 / L.r, -1) = L.dot L.uM (L.r - 1 + 1 / L.d2, 1, -L.r) := by
      have := r0.ne'
      simp only [Letters.dot]; field_simp
    have ez : L.s / L.d2 / L.s = 1 / L.d2 := by
      have := T.s0.ne'
      field_simp
    rw [e] at i
    rw [ez]
    simp only [Letters.dot, Letters.uM] at i
    linear_combination i

theorem tricappedWithOneParallelOuterFaceAndFailedShapeTestIsLocallyRupert :
    TricappedWithOneParallelOuterFaceAndFailedShapeTestIsLocallyRupert := by
  intro x b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c2 c3 h12 h13 h23 ht
  by_contra hN
  exact ht (capOne_tests_of_not_locallyRupert x b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c2 c3 h12 h13 h23 hN).1

theorem tricappedWithOneParallelOuterFaceAndSmallThirdNumberIsLocallyRupert :
    TricappedWithOneParallelOuterFaceAndSmallThirdNumberIsLocallyRupert := by
  intro x b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c2 c3 h12 h13 h23 s t h r hc
  by_contra hN
  exact (not_lt.2 hc) (capOne_tests_of_not_locallyRupert x b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c2 c3 h12 h13 h23 hN).2

/-! The first example: the conditions on the numbers hold (with `b_ij b_ji > d_i d_j`, which every such solid has), the simplest test is
passed, and the second test fails. -/
example : ¬ CapOneShapeTests 1 (3 / 4) (61 / 100) 10 20 6 2 (10 / 3) 5 := by
  unfold CapOneShapeTests Minimality.CapOne.Tests
  norm_num

example : (1 : ℝ) * 10 < 3 / 4 * 20 ∧ (1 : ℝ) * 2 < 61 / 100 * (10 / 3) ∧ (10 : ℝ) * 2 < 6 * 5 ∧
    (2 / 5 / (3 / 5) + (1 - 2 / 5)) * (1 / 2 / 10) < (1 - 1 / 2 * (1 - 3 / 5)) * (2 / 5 / (2 : ℝ)) := by
  norm_num

/-! The second example. -/
example : let d₂ : ℝ := 2; let b₂₁ : ℝ := 4; let b₂₃ : ℝ := 6 / 5; let d₃ : ℝ := 10; let b₃₁ : ℝ := 50 / 3; let b₃₂ : ℝ := 25
    d₂ < 3 / 4 * b₂₁ ∧ d₃ < 61 / 100 * b₃₁ ∧ d₂ * d₃ < b₂₃ * b₃₂ ∧
    (1 - d₂ / b₂₁ * (1 - b₂₃ / d₂)) * (d₃ / b₃₂ / d₃) ≤ (d₃ / b₃₂ / (d₃ / b₃₁) + (1 - d₃ / b₃₂)) * (d₂ / b₂₁ / d₂) := by
  norm_num

end MinimalityExtra
