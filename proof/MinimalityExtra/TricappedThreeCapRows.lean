module

public import MinimalityExtra.TricappedCapSmallShapeClosed

/-!
# A shape test for a tetrahedron with three caps, for all lengths and angles

The outer faces at the caps `5` and `6` of the solid do not pass in front of the hub (`1 ≤ d₂`, `1 ≤ d₃`). A few inequalities in the
scalar products of the edges at the hub, which hold if the solid is not locally Rupert, contradict each other if the nine numbers of
the caps fail a test.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.TricappedRows Minimality.CapSmall

namespace Minimality.CapRows

/-- The rows contradict each other. Here `g = l·a`, `U = l·b`, `x = -w·a`, `y = -w·b`, `v = m·b` for the edges `l, m, w` at the
hub and `a = l - w`, `b = m - w`. -/
theorem contradiction {f s p q r t h x y g U v : ℝ} (s0 : 0 < s) (sp : s < p) (p1 : p < 1) (q0 : 0 ≤ q) (r0 : 0 ≤ r) (r1 : r < 1)
    (t0 : 0 ≤ t) (h0 : 0 ≤ h) (f0 : 0 ≤ f) (f1 : f ≤ 1) (y0 : 0 < y) (T : 0 < g + x)
    (A : x ≤ s * y) (B : f * g ≤ U) (K : g ≤ s * (U + y - x) + s * r * x) (CL : 0 ≤ U + q * y - p * v)
    (D : U + q * y - p * v ≤ (1 - r) * (g - p * (U + y - x) + q * x))
    (C : 0 ≤ g - p * U + t / h * (U - p * v) + (t - t / h) * x + (t / h - p * t) * y)
    (test : ¬ Test f s p q r t h) : False := by
  have k0 : 0 ≤ t / h := div_nonneg t0 h0
  set k := t / h with hk
  set R := g - p * (U + y - x) + q * x with hR
  have R0' : 0 ≤ R := nonneg_of_mul_nonneg_right (CL.trans D) (sub_pos.2 r1)
  have x0 : 0 < x := by
    by_contra hx
    rw [not_lt] at hx
    have g0 : 0 < g := by linarith
    have U0 : 0 ≤ U := (mul_nonneg f0 g0.le).trans B
    have n0 : 0 < U + y - x := by linarith
    have e : (q + s * r) * x = (p - s) * (U + y - x) + (s * (U + y - x) + s * r * x - g) + R := by rw [hR]; ring
    have h1 := mul_pos (sub_pos.2 sp) n0
    have h2 := mul_nonpos_of_nonneg_of_nonpos (add_nonneg q0 (mul_nonneg s0.le r0)) hx
    linarith
  have fs : 0 < 1 - f * s := by
    have := mul_le_of_le_one_left s0.le f1
    linarith [sp.trans p1]
  set b0 := (p - s) / (1 - f * s) with hb0
  set d0 := (1 - f * p) / (1 - f * s) with hd0
  have b00 : 0 < b0 := div_pos (sub_pos.2 sp) fs
  have d00 : 0 ≤ d0 := by
    refine div_nonneg ?_ fs.le
    have := mul_le_of_le_one_left (s0.trans sp).le f1
    linarith
  set R0 := q + s * r + b0 * (1 - f * s * r) with hR0
  have eR : R = R0 * x - b0 * y - b0 * (U - f * g) - d0 * (s * (U + y - x) + s * r * x - g) := by
    have : 1 - s * f ≠ 0 := by rw [mul_comm]; exact fs.ne'
    rw [hR, hR0, hb0, hd0]
    field_simp
    ring
  have le : R + b0 * y ≤ R0 * x := by
    have h1 := mul_nonneg b00.le (sub_nonneg.2 B)
    have h2 := mul_nonneg d00 (sub_nonneg.2 K)
    linarith
  have ys : x / s ≤ y := by rw [div_le_iff₀ s0]; linarith
  set A0 := p + q + k - t with hA0
  set j := p * (1 - t) + k * (1 - q) with hj
  set M := 1 + (1 - r) * k with hM
  have main : A0 * x ≤ M * R + j * y := by
    have e : g - p * U + k * (U - p * v) + (t - k) * x + (k - p * t) * y = R - A0 * x + j * y + k * (U + q * y - p * v) := by
      rw [hR, hA0, hj]; ring
    have := mul_le_mul_of_nonneg_left D k0
    have eM : M * R = R + k * ((1 - r) * R) := by rw [hM]; ring
    linarith
  apply test
  change b0 / s ≤ R0 ∧ (A0 ≤ j * R0 / b0 ∨ A0 ≤ M * (R0 - b0 / s) + j / s)
  have le' : R ≤ (R0 - b0 / s) * x := by
    have h1 := mul_le_mul_of_nonneg_left ys b00.le
    have e : (R0 - b0 / s) * x = R0 * x - b0 * (x / s) := by ring
    linarith
  have first : b0 / s ≤ R0 := sub_nonneg.1 (nonneg_of_mul_nonneg_left (R0'.trans le') x0)
  refine ⟨first, ?_⟩
  have M0 : 0 ≤ M := by
    have := mul_nonneg (sub_pos.2 r1).le k0
    linarith
  rcases le_or_gt (j / b0) M with c | c
  · right
    refine le_of_mul_le_mul_right ?_ x0
    have jM : j ≤ M * b0 := (div_le_iff₀ b00).1 c
    have h1 := mul_le_mul_of_nonneg_left ys (sub_nonneg.2 jM)
    have h2 := mul_le_mul_of_nonneg_left (show R ≤ R0 * x - b0 * y by linarith) M0
    have e : (M * (R0 - b0 / s) + j / s) * x = M * (R0 * x) - (M * b0 - j) * (x / s) := by ring
    linarith
  · left
    refine le_of_mul_le_mul_right ?_ x0
    have j0 : 0 ≤ j / b0 := M0.trans c.le
    have h1 := mul_le_mul_of_nonneg_right c.le R0'
    have h2 := mul_le_mul_of_nonneg_left le j0
    have e : j / b0 * (R + b0 * y) = j / b0 * R + j * y := by
      have := b00.ne'
      field_simp
    have e' : j / b0 * (R0 * x) = j * R0 / b0 * x := by ring
    linarith

/-- The quadrilateral views of the numbering `1 2 3` at the limit direction `m - (1 - β) l - β w`, for `η ≤ β ≤ r`: the hub is not
above the corner `1` and the cap `5`. -/
theorem quadEnds {L : Letters} (R : Rows30 L) (d20 : 0 < L.d2) (b320 : 0 < L.b32) (b120 : 0 < L.b12) (h12 : L.b12 < L.d1)
    (h21 : L.d2 < L.b21) (lam : 0 < L.lam) (η0 : 0 < L.η) (ηr : L.η < L.r) (r1 : L.r < 1) {β1 : ℝ} (lo : L.η ≤ β1) (hi : β1 ≤ L.r) :
    0 ≤ L.dot (1, 0, 0) (-(1 - β1), 1, -β1) ∧ 0 ≤ L.dot L.uL (-(1 - β1), 1, -β1) := by
  set β0 := (L.η + L.r) / 2 with hβ0
  have hβ : L.η < β0 := by rw [hβ0]; linarith
  have βr : β0 < L.r := by rw [hβ0]; linarith
  have β01 : β0 < 1 := βr.trans r1
  set ε := min ((1 - β0) / 2) (1 / (2 * L.d2)) with hε
  have ε0 : 0 < ε := lt_min (by linarith) (by positivity)
  have εa : ε ≤ (1 - β0) / 2 := min_le_left _ _
  have εb : L.d2 * ε ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right ((1 - β0) / 2) (1 / (2 * L.d2))) d20.le
    have e : L.d2 * (1 / (2 * L.d2)) = 1 / 2 := by
      have := d20.ne'
      field_simp
    linarith
  set v : ℝ × ℝ × ℝ := (-(1 - β1), 1, -β1) with hv
  set v1 : ℝ × ℝ × ℝ := (-(1 - β0 - ε), 1, -β0) with hv1
  have h5 : ∀ a b c : ℝ, L.h a b c 5 = L.dot L.uL (a, b, c) / L.lam := by
    intro a b c
    have e : L.h a b c 5 = (-L.d1 * (a * L.g11 + b * L.g12 + c * L.g13) + L.b12 * (a * L.g12 + b * L.g22 + c * L.g23) +
        L.b13 * (a * L.g13 + b * L.g23 + c * L.g33)) / L.D1 := rfl
    have d1 : L.d1 ≠ 0 := (b120.trans h12).ne'
    have D : L.D1 ≠ 0 := fun h => lam.ne' (by rw [Letters.lam, h, zero_div])
    rw [e, Letters.lam, div_div_eq_mul_div]
    congr 1
    simp only [Letters.dot, Letters.uL, Letters.p, Letters.q]
    field_simp
  have key : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      let z : ℝ × ℝ × ℝ := (-(1 - β1) + θ * (-(1 - β0 - ε) - -(1 - β1)), 1, -β1 + θ * (-β0 - -β1))
      0 ≤ L.dot (1, 0, 0) z ∧ 0 ≤ L.dot L.uL z / L.lam := by
    intro θ θ0 θ1 z
    set β := β1 + θ * (β0 - β1) with hb
    set α := 1 - β - θ * ε with hα
    have θ1' : 0 ≤ 1 - θ := sub_nonneg.2 θ1
    have hb1 : L.η < β := by
      have h1 := mul_pos θ0 (sub_pos.2 hβ)
      have h2 := mul_nonneg θ1' (sub_nonneg.2 lo)
      rw [hb]; linear_combination h1 + h2
    have br : β < L.r := by
      have h1 := mul_pos θ0 (sub_pos.2 βr)
      have h2 := mul_nonneg θ1' (sub_nonneg.2 hi)
      rw [hb]; linear_combination h1 + h2
    have θε : θ * ε ≤ ε := mul_le_of_le_one_left ε0.le θ1
    have θε0 : 0 < θ * ε := mul_pos θ0 ε0
    have α0 : 0 < α := by
      have h1 := mul_nonneg θ1' (show 0 ≤ 1 - β1 by linarith)
      have h2 := mul_pos θ0 (show 0 < 1 - β0 - ε by linarith)
      rw [hα, hb]; linear_combination h1 + h2
    have α1 : α ≤ 1 := by rw [hα]; linarith
    have c1 : L.d2 * (1 - α - β) < 1 := by
      have e : 1 - α - β = θ * ε := by rw [hα]; ring
      rw [e]; linarith [mul_le_mul_of_nonneg_left θε d20.le]
    have c2 : L.b12 * α < L.d1 := lt_of_le_of_lt (mul_le_of_le_one_right b120.le α1) h12
    have c3 : L.d3 < L.b32 * β := by
      have := (div_lt_iff₀ b320).1 hb1
      linarith
    have c4 : L.d2 * α < L.b21 := lt_of_le_of_lt (mul_le_of_le_one_right d20.le α1) h21
    have c5 : L.d2 * β < L.b23 := by
      have := (lt_div_iff₀ d20).1 br
      linarith
    have k := R.p123.quad α β α0 (η0.trans hb1) (by rw [hα]; linarith) c1 c2 c3 c4 c5
    dsimp only at k
    rw [h_one, h5] at k
    have e : (-α, (1 : ℝ), -β) = z := by
      simp only [z, hα, hb, Prod.mk.injEq, true_and]
      constructor <;> ring
    rw [e] at k
    exact ⟨k.1, k.2.1⟩
  have lin : ∀ (f : ℝ × ℝ × ℝ) (θ : ℝ), L.dot f (-(1 - β1) + θ * (-(1 - β0 - ε) - -(1 - β1)), 1, -β1 + θ * (-β0 - -β1)) =
      L.dot f v + θ * (L.dot f v1 - L.dot f v) := by
    intro f θ; simp only [Letters.dot, hv, hv1]; ring
  have g1 : 0 ≤ L.dot (1, 0, 0) v := lim0 (b := L.dot (1, 0, 0) v1 - L.dot (1, 0, 0) v) fun θ a b => by
    rw [← lin]; exact (key θ a b).1
  have g2 : 0 ≤ L.dot L.uL v / L.lam := lim0 (b := (L.dot L.uL v1 - L.dot L.uL v) / L.lam) fun θ a b => by
    have := (key θ a b).2
    rw [lin] at this
    linear_combination this
  refine ⟨g1, ?_⟩
  have := mul_nonneg g2 lam.le
  rwa [div_mul_cancel₀ _ lam.ne'] at this

/-- The rows, for the solid: `contradiction` applied to its scalar products. -/
theorem locallyRupert_of_failedTest (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ f : ℝ) (hS : Solid x)
    (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃)
    (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c2 : 1 ≤ d₂) (c3 : 1 ≤ d₃) (c1 : d₁ ≤ 1 ∨ 1 < d₃)
    (h12 : b₁₂ < d₁) (h13 : b₁₃ < d₁) (h23 : b₂₃ < d₂) (f0 : 0 ≤ f) (f1 : f ≤ 1)
    (B : ¬ IsLocallyRupert (univ.image x) →
      f * ⟪x 1 - x 0, (x 1 - x 0) - (x 3 - x 0)⟫ ≤ ⟪x 1 - x 0, (x 2 - x 0) - (x 3 - x 0)⟫)
    (test : ¬ Test f (d₂ / b₂₁) (b₁₂ / d₁) (b₁₃ / d₁) (b₂₃ / d₂) (d₃ / b₃₁) (d₃ / b₃₂)) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  set L : Letters := ⟨d₁, b₁₂, b₁₃, d₂, b₂₁, b₂₃, d₃, b₃₁, b₃₂, ⟪x 1 - x 0, x 1 - x 0⟫, ⟪x 2 - x 0, x 2 - x 0⟫,
    ⟪x 3 - x 0, x 3 - x 0⟫, ⟪x 1 - x 0, x 2 - x 0⟫, ⟪x 1 - x 0, x 3 - x 0⟫, ⟪x 2 - x 0, x 3 - x 0⟫⟩ with hL
  have M : Model x L := ⟨hS.injective, hS, n1, n2, n3, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ex : ⟪x 1 - x 0, (x 1 - x 0) - (x 3 - x 0)⟫ = L.g11 - L.g13 := by rw [inner_sub_right, ← M.g11, ← M.g13]
  have ey : ⟪x 1 - x 0, (x 2 - x 0) - (x 3 - x 0)⟫ = L.g12 - L.g13 := by rw [inner_sub_right, ← M.g12, ← M.g13]
  replace B := B hN
  rw [ex, ey] at B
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
  have h21 : L.d2 < L.b21 :=
    lt_of_mul_lt_mul_left (p12.trans_le (mul_le_mul_of_nonneg_right h12.le b210.le)) d10.le
  have h31 : L.d3 < L.b31 :=
    lt_of_mul_lt_mul_left (p13.trans_le (mul_le_mul_of_nonneg_right h13.le b310.le)) d10.le
  have h32 : L.d3 < L.b32 :=
    lt_of_mul_lt_mul_left (p23.trans_le (mul_le_mul_of_nonneg_right h23.le b320.le)) d20.le
  have D1 : 1 < L.D1 := by
    have k := one_lt_D Tn.rot M.inj hN
    unfold Letters.D1; rw [a1, a2, a3]; simp only [Minimality.TricappedInterval.D] at k; linarith
  have lam : 0 < L.lam := div_pos (zero_lt_one.trans D1) d10
  have s0 : 0 < L.s := div_pos d20 b210
  have sp : L.s < L.p := by
    unfold Letters.s Letters.p
    rw [div_lt_div_iff₀ b210 d10]; linarith
  have p1 : L.p < 1 := (div_lt_one d10).2 h12
  have q0 : 0 < L.q := div_pos b130 d10
  have r1 : L.r < 1 := (div_lt_one d20).2 h23
  have t0 : 0 < L.t := div_pos d30 b310
  have η0 : 0 < L.η := div_pos d30 b320
  have ηr : L.η < L.r := by
    unfold Letters.η Letters.r
    rw [div_lt_div_iff₀ b320 d20]; linarith
  have r0 : 0 < L.r := η0.trans ηr
  have R := rows30 M hN
  have qB := (quadEnds R d20 b320 b120 h12 h21 lam η0 ηr r1 le_rfl ηr.le).1
  have qD := (quadEnds R d20 b320 b120 h12 h21 lam η0 ηr r1 ηr.le le_rfl).2
  have ic : ∀ π : Equiv.Perm (Fin 7), univ.image (x ∘ π) = univ.image x := fun π => by
    rw [← Finset.image_image, Finset.image_univ_equiv]
  -- the two views with a cap against the base
  have rCL : 0 ≤ L.dot L.uL vy := by
    have k := R.p132.capAgainstBase (show L.d3 ≤ L.b32 from h32.le)
    have e : L.swap.h 0 1 (-1) 5 = L.dot L.uL vy / L.lam := by
      rw [h_swap, show perm132 5 = 5 by decide]
      have e : L.h 0 (-1) 1 5 = (-L.d1 * (0 * L.g11 + -1 * L.g12 + 1 * L.g13) + L.b12 * (0 * L.g12 + -1 * L.g22 + 1 * L.g23) +
          L.b13 * (0 * L.g13 + -1 * L.g23 + 1 * L.g33)) / L.D1 := rfl
      have d1 := d10.ne'
      have D := (zero_lt_one.trans D1).ne'
      rw [e, Letters.lam]
      simp only [Letters.dot, Letters.uL, Letters.p, Letters.q, vy]
      field_simp
    rw [e] at k
    have := mul_nonneg k lam.le
    rwa [div_mul_cancel₀ _ lam.ne'] at this
  have D2 : 1 < L.D2 := by
    have k := one_lt_D Tn M.inj hN
    unfold Letters.D2; rw [a4, a5, a6]; exact k
  have mu : 0 < L.mu := div_pos (zero_lt_one.trans D2) b210
  have rK : 0 ≤ L.dot L.uM (-1, 0, 1) := by
    have k := (rows M.rot (by rw [ic]; exact hN)).capAgainstBase (show L.d3 ≤ L.b31 from h31.le)
    have e : L.rot.h 0 1 (-1) 5 = L.dot L.uM (-1, 0, 1) / L.mu := by
      rw [h_rot, show perm231 5 = 6 by decide]
      have e : L.h (-1) 0 1 6 = (L.b21 * (-1 * L.g11 + 0 * L.g12 + 1 * L.g13) - L.d2 * (-1 * L.g12 + 0 * L.g22 + 1 * L.g23) +
          L.b23 * (-1 * L.g13 + 0 * L.g23 + 1 * L.g33)) / L.D2 := rfl
      have d2 := d20.ne'
      have b21 := b210.ne'
      have D := (zero_lt_one.trans D2).ne'
      rw [e, Letters.mu]
      simp only [Letters.dot, Letters.uM, Letters.s, Letters.r]
      field_simp
      ring
    rw [e] at k
    have := mul_nonneg k mu.le
    rwa [div_mul_cancel₀ _ mu.ne'] at this
  -- the corner `1` and the edge to the corner `3`
  have T : 0 < L.g11 - L.g13 + (L.g33 - L.g13) := by
    have k : 0 < ⟪x 1 - x 3, x 1 - x 3⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (M.inj.ne (by decide)))
    rw [show x 1 - x 3 = (x 1 - x 0) - (x 3 - x 0) by abel, real_inner_sub_sub_self, ← M.g11, ← M.g13, ← M.g33] at k
    linarith
  -- the two rows that depend on the side of `d₁`
  have key : L.g33 - L.g13 ≤ L.s * (L.g33 - L.g23) ∧ L.g23 < L.g33 ∧ 0 ≤ L.dot L.uW (1, -L.p, -(1 - L.p)) := by
    by_cases dle : d₁ ≤ 1
    · obtain ⟨N, -, C⟩ := capSmall_rows x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 dle c2 c3 h12 h13 h23 hN
      obtain ⟨-, -, y0, rA, -, rC, -⟩ := C
      have eU : ⟪x 3 - x 0, (x 1 - x 0) - (x 3 - x 0)⟫ = L.g13 - L.g33 := by
        rw [inner_sub_right, real_inner_comm (x 1 - x 0), ← M.g13, ← M.g33]
      have ef : -⟪x 3 - x 0, (x 2 - x 0) - (x 3 - x 0)⟫ = L.g33 - L.g23 := by
        rw [inner_sub_right, real_inner_comm (x 2 - x 0), ← M.g23, ← M.g33, neg_sub]
      have eB : ⟪(x 2 - x 0) - (x 3 - x 0), (x 2 - x 0) - (x 3 - x 0)⟫ = L.g22 - 2 * L.g23 + L.g33 := by
        rw [real_inner_sub_sub_self, ← M.g22, ← M.g23, ← M.g33]
      rw [ef] at y0
      rw [eU, ef] at rA
      rw [ex, ey, eU, ef, eB] at rC
      change 0 ≤ L.g13 - L.g33 + L.s * (L.g33 - L.g23) at rA
      change 0 ≤ L.η / L.t * ((L.g11 - L.g13) - L.p * (L.g12 - L.g13)) + ((L.g12 - L.g13) + (L.g33 - L.g23)) -
        L.p * (L.g22 - 2 * L.g23 + L.g33) + (1 - L.η) * ((L.g13 - L.g33) + L.p * (L.g33 - L.g23)) at rC
      refine ⟨by linarith, by linarith, ?_⟩
      have kH : L.k * (L.η / L.t) = 1 := by
        have := b310.ne'
        have := b320.ne'
        have := d30.ne'
        unfold Letters.k Letters.η Letters.t; field_simp
      have i := mul_nonneg (div_pos b320 b310).le rC
      change 0 ≤ L.k * _ at i
      have ek : L.k * L.η = L.t := by
        have := b310.ne'
        have := b320.ne'
        unfold Letters.k Letters.η Letters.t; field_simp
      simp only [Letters.dot, Letters.uW]
      linear_combination i + ((L.g11 - L.g13) - L.p * (L.g12 - L.g13)) * kH -
        ((L.g13 - L.g33) + L.p * (L.g33 - L.g23)) * ek
    · have d31 : 1 < d₃ := c1.resolve_left dle
      have d11 : 1 ≤ d₁ := (not_le.1 dle).le
      by_contra c
      refine hN (isLocallyRupert_of_shape (L := L) (fun S G R => c ?_) M d11 c2 d31 h12 h13 h23)
      have qs := quadW S R le_rfl S.ratios.sp.le
      have qp := quadW S R S.ratios.sp.le le_rfl
      have y := (basicRows S G R).1
      have i := qs.1
      simp only [Letters.dot, vw] at i
      exact ⟨by linarith, y, qp.2.1⟩
  obtain ⟨rA, y0, rC⟩ := key
  have ek : L.k = L.t / L.η := by
    have := b310.ne'
    have := b320.ne'
    have := d30.ne'
    unfold Letters.k Letters.η Letters.t; field_simp
  refine contradiction (x := L.g33 - L.g13) (y := L.g33 - L.g23) (g := L.g11 - L.g13) (U := L.g12 - L.g13) (v := L.g22 - L.g23)
    s0 sp p1 q0.le r0.le r1 t0.le η0.le f0 f1 (sub_pos.2 y0) T rA B ?_ ?_ ?_ ?_ test
  · simp only [Letters.dot, Letters.uM] at rK
    linear_combination rK
  · simp only [Letters.dot, Letters.uL, vy] at rCL
    linear_combination rCL
  · simp only [Letters.dot, Letters.uL] at qD
    linear_combination qD
  · rw [← ek]
    simp only [Letters.dot, Letters.uW] at rC
    linear_combination rC

end Minimality.CapRows

namespace MinimalityExtra

open Minimality.CapRows

/-- **A shape test from the row of level `η`.** The outer faces at the caps `5` and `6` do not pass in front of the hub, and
`d₁ ≤ 1` or `1 < d₃`. If `Minimality.CapRows.Test` fails at `f = 1 - d₃ / b₃₂`, then the solid is locally Rupert, for all lengths
and angles. -/
theorem tricappedWithFailedCapRowsTestIsLocallyRupert (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ)
    (hS : Solid x) (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃)
    (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c2 : 1 ≤ d₂) (c3 : 1 ≤ d₃) (c1 : d₁ ≤ 1 ∨ 1 < d₃)
    (h12 : b₁₂ < d₁) (h13 : b₁₃ < d₁) (h23 : b₂₃ < d₂)
    (test : ¬ Test (1 - d₃ / b₃₂) (d₂ / b₂₁) (b₁₂ / d₁) (b₁₃ / d₁) (b₂₃ / d₂) (d₃ / b₃₁) (d₃ / b₃₂)) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨d, b, Tn, ⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9⟩ :=
    (show Model x ⟨d₁, b₁₂, b₁₃, d₂, b₂₁, b₂₃, d₃, b₃₁, b₃₂, ⟪x 1 - x 0, x 1 - x 0⟫, ⟪x 2 - x 0, x 2 - x 0⟫,
      ⟪x 3 - x 0, x 3 - x 0⟫, ⟪x 1 - x 0, x 2 - x 0⟫, ⟪x 1 - x 0, x 3 - x 0⟫, ⟪x 2 - x 0, x 3 - x 0⟫⟩ from
      ⟨hS.injective, hS, n1, n2, n3, rfl, rfl, rfl, rfl, rfl, rfl⟩).tent
  dsimp only at a1 a2 a3 a4 a5 a6 a7 a8 a9
  have d10 : 0 < d₁ := a1 ▸ Tn.ci.d0
  have d20 : 0 < d₂ := a4 ▸ Tn.cj.d0
  have d30 : 0 < d₃ := a7 ▸ Tn.ck.d0
  have b320 : 0 < b₃₂ := a9 ▸ Tn.ck.b1
  have p23 : d₂ * d₃ < b₂₃ * b₃₂ := by rw [a4, a6, a7, a9]; exact Tn.jk
  have h32 : d₃ < b₃₂ :=
    lt_of_mul_lt_mul_left (p23.trans_le (mul_le_mul_of_nonneg_right h23.le b320.le)) d20.le
  have η1 : d₃ / b₃₂ < 1 := (div_lt_one b320).2 h32
  have η0 : 0 < d₃ / b₃₂ := div_pos d30 b320
  refine locallyRupert_of_failedTest x _ _ _ _ _ _ _ _ _ _ hS n1 n2 n3 c2 c3 c1 h12 h13 h23 (by linarith) (by linarith)
    (fun hN => ?_) test
  set L : Letters := ⟨d₁, b₁₂, b₁₃, d₂, b₂₁, b₂₃, d₃, b₃₁, b₃₂, ⟪x 1 - x 0, x 1 - x 0⟫, ⟪x 2 - x 0, x 2 - x 0⟫,
    ⟪x 3 - x 0, x 3 - x 0⟫, ⟪x 1 - x 0, x 2 - x 0⟫, ⟪x 1 - x 0, x 3 - x 0⟫, ⟪x 2 - x 0, x 3 - x 0⟫⟩ with hL
  have M : Model x L := ⟨hS.injective, hS, n1, n2, n3, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have b120 : 0 < b₁₂ := a2 ▸ Tn.ci.b0
  have p12 : d₁ * d₂ < b₁₂ * b₂₁ := by rw [a1, a2, a4, a5]; exact Tn.ij
  have b210 : 0 < b₂₁ := pos_of_mul_pos_right ((mul_pos d10 d20).trans p12) b120.le
  have h21 : d₂ < b₂₁ :=
    lt_of_mul_lt_mul_left (p12.trans_le (mul_le_mul_of_nonneg_right h12.le b210.le)) d10.le
  have D1 : 1 < L.D1 := by
    have k := one_lt_D Tn.rot M.inj hN
    change 1 < 1 - d₁ + b₁₂ + b₁₃
    rw [a1, a2, a3]; simp only [Minimality.TricappedInterval.D] at k; linarith
  have r1 : L.r < 1 := (div_lt_one d20).2 h23
  have ηr : L.η < L.r := by
    change d₃ / b₃₂ < b₂₃ / d₂
    rw [div_lt_div_iff₀ b320 d20]; linarith
  have k := (quadEnds (rows30 M hN) (L := L) d20 b320 b120 h12 h21 (div_pos (zero_lt_one.trans D1) d10) η0 ηr r1
    le_rfl ηr.le).1
  change 0 ≤ L.dot (1, 0, 0) (-(1 - d₃ / b₃₂), 1, -(d₃ / b₃₂)) at k
  simp only [Letters.dot, hL] at k
  rw [inner_sub_right (x 1 - x 0) (x 1 - x 0) (x 3 - x 0), inner_sub_right (x 1 - x 0) (x 2 - x 0) (x 3 - x 0)]
  linear_combination k

/-- **A shape test from the levels in the base plane.** As `tricappedWithFailedCapRowsTestIsLocallyRupert`, but with
`f = 1 - (d₁ + d₃ - 1 - b₁₂) / (b₃₂ - b₁₂)`, if `d₁ + d₃ - 1 < b₃₂`. -/
theorem tricappedWithFailedLevelRowsTestIsLocallyRupert (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ)
    (hS : Solid x) (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃)
    (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c2 : 1 ≤ d₂) (c3 : 1 ≤ d₃) (c1 : d₁ ≤ 1 ∨ 1 < d₃)
    (h12 : b₁₂ < d₁) (h13 : b₁₃ < d₁) (h23 : b₂₃ < d₂) (lev : d₁ + d₃ - 1 < b₃₂)
    (test : ¬ Test (1 - (d₁ + d₃ - 1 - b₁₂) / (b₃₂ - b₁₂)) (d₂ / b₂₁) (b₁₂ / d₁) (b₁₃ / d₁) (b₂₃ / d₂) (d₃ / b₃₁)
      (d₃ / b₃₂)) :
    IsLocallyRupert (univ.image x) := by
  have m : 0 < b₃₂ - b₁₂ := by linarith
  have e0 : 0 ≤ (d₁ + d₃ - 1 - b₁₂) / (b₃₂ - b₁₂) := div_nonneg (by linarith) m.le
  have e1 : (d₁ + d₃ - 1 - b₁₂) / (b₃₂ - b₁₂) ≤ 1 := (div_le_one m).2 (by linarith)
  refine locallyRupert_of_failedTest x _ _ _ _ _ _ _ _ _ _ hS n1 n2 n3 c2 c3 c1 h12 h13 h23 (by linarith) (by linarith)
    (fun hN => ?_) test
  have k := (levelsInTheBasePlaneOfTricappedNoperts x _ _ _ _ _ _ _ _ _ hS n1 n2 n3 h12.le h13.le h23.le hN).1
    (by linarith) lev
  dsimp only at k
  rw [inner_sub_right (x 1 - x 0) (x 1 - x 0) (x 3 - x 0), inner_sub_right (x 1 - x 0) (x 2 - x 0) (x 3 - x 0)]
  refine le_of_mul_le_mul_left ?_ m
  have e : (b₃₂ - b₁₂) * (1 - (d₁ + d₃ - 1 - b₁₂) / (b₃₂ - b₁₂)) = 1 + b₃₂ - d₃ - d₁ := by
    have := m.ne'
    field_simp
    ring
  rw [← mul_assoc, e]
  exact k

/-! ### An example -/

/-- A solid with the numbers `d = 41/40, 41/40, 21/20`, `p, q, r = 3/4, 37/40, 13/20`, `s, t, h = 11/20, 21/40, 3/5`. -/
noncomputable def exThreeCapRows : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[20 / 37, 35 / 74, -21 / 74], !₂[-1640 / 2707, 1230 / 2707, 1517 / 2707],
    !₂[16400 / 22043, -9020 / 22043, 5863 / 22043]]

theorem exThreeCapRows_solid : Solid exThreeCapRows := by
  have key : ∀ (f : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ f, ∀ j,
      (j ∈ f → ⟪!₂[a, c, e], exThreeCapRows j⟫ = ⟪!₂[a, c, e], exThreeCapRows i⟫) ∧
        (j ∉ f → ⟪!₂[a, c, e], exThreeCapRows j⟫ < ⟪!₂[a, c, e], exThreeCapRows i⟫)) →
      ∃ m, IsOuterNormal exThreeCapRows f m := fun f a c e h => ⟨_, h⟩
  intro f hf
  simp only [faces, mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-3) (-5) ?_
  on_goal 2 => refine key _ 0 (-13) (-20) ?_
  on_goal 3 => refine key _ (-21) 0 (-40) ?_
  on_goal 4 => refine key _ (-37) 0 (-40) ?_
  on_goal 5 => refine key _ (-3) (-4) 0 ?_
  on_goal 6 => refine key _ (-11) (-20) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 21 21 1 ?_
  on_goal 9 => refine key _ 41 1 41 ?_
  on_goal 10 => refine key _ 1 41 41 ?_
  all_goals
    intro i hi j
    fin_cases hi <;> fin_cases j <;> simp [exThreeCapRows, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

example : IsLocallyRupert (univ.image exThreeCapRows) := by
  refine tricappedWithFailedLevelRowsTestIsLocallyRupert exThreeCapRows (41 / 40) (123 / 160) (1517 / 1600) (41 / 40) (41 / 22)
    (533 / 800) (21 / 20) 2 (7 / 4) exThreeCapRows_solid ?_ ?_ ?_ (by norm_num) (by norm_num) (Or.inr (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  iterate 3
    · unfold IsCapWithNumbers
      ext i
      fin_cases i <;> simp [exThreeCapRows] <;> norm_num
  · unfold Test
    norm_num

theorem tricappedThatFailsTheRowsTestIsLocallyRupert : TricappedThatFailsTheRowsTestIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ f hS n1 n2 n3 c2 c3 c1 h12 h13 h23 hf test
  rcases hf with rfl | ⟨lev, rfl⟩
  · exact tricappedWithFailedCapRowsTestIsLocallyRupert x _ _ _ _ _ _ _ _ _ hS n1 n2 n3 c2 c3 c1 h12 h13 h23 test
  · exact tricappedWithFailedLevelRowsTestIsLocallyRupert x _ _ _ _ _ _ _ _ _ hS n1 n2 n3 c2 c3 c1 h12 h13 h23 lev test

end MinimalityExtra
