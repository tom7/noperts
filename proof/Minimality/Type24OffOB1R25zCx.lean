module

public import Minimality.Type24OffOB1R25zEx

/-!
# Type 24 off-`OB1`: the cross combinations of `R25zThin` are empty (job R25ZCX)

nopert229 notes/RESMAP-OFFOB1.md section R25ZCX.  On `R25z` with `d = x 4 - x 5`, `Y = ⟪N3, x 6 - x 2⟫`:
`Y > 0` forces `⟪N1, d⟫ > 0` and `Y < 0` forces `⟪N0, d⟫ < 0`.  Gram decomposition along `(u0, d, cross u0 d)`;
the signs follow from `4`, `2`, `6` lying inside facets `016` / `012` and `3`-facet `0345`, and `z2 < z4`
(`r25z_lt4`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- Sign bookkeeping for `r25zcx_N1` (`c = ⟪N3, L⟫`, `K2 = ⟪x6 - x2, L⟫`, `K4 = ⟪x6 - x4, L⟫`, `l = ⟪N1, L⟫`). -/
theorem r25zcx_alg1 {U Q c K2 K4 l p A Y n2 n4 : ℝ} (hU : 0 < U) (hQ : 0 < Q) (hA : A < 0)
    (a : U * Q * Y = K2 * c) (b : K4 * c < 0) (c' : U * Q * n4 = -K4 * l) (hn4 : n4 < 0)
    (d : U * Q * n2 = A * U * p - K2 * l) (hn2 : n2 < 0) (hY : 0 < Y) : 0 < p := by
  have hUQ : 0 < U * Q := mul_pos hU hQ
  have hK4l : 0 < K4 * l := by
    have : U * Q * n4 < 0 := mul_neg_of_pos_of_neg hUQ hn4
    linarith
  have hK4 : 0 < K4 ^ 2 := by
    have : K4 ≠ 0 := by rintro rfl; simp at b
    positivity
  have hcl : c * l < 0 := by
    by_contra h; push Not at h
    have : 0 ≤ c * l * K4 ^ 2 := mul_nonneg h hK4.le
    nlinarith [mul_pos hK4l (neg_pos.mpr b)]
  have hc2 : 0 < c ^ 2 := by
    have : c ≠ 0 := by rintro rfl; simp at b
    positivity
  have hKl : K2 * l < 0 := by
    by_contra h; push Not at h
    have h1 : 0 < U * Q * Y := mul_pos hUQ hY
    have h2 : 0 ≤ (K2 * l) * c ^ 2 := mul_nonneg h hc2.le
    have : (U * Q * Y) * (c * l) = (K2 * l) * c ^ 2 := by rw [a]; ring
    nlinarith [mul_neg_of_pos_of_neg h1 hcl]
  have hAUp : A * U * p < 0 := by
    have : U * Q * n2 < 0 := mul_neg_of_pos_of_neg hUQ hn2
    linarith
  by_contra h; push Not at h
  have : 0 ≤ A * U * p := mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hA.le hU.le) h
  linarith

/-- Sign bookkeeping for `r25zcx_N0` (`K42 = ⟪x4 - x2, L⟫`, `B = z4 - z2`, `l = ⟪N0, L⟫`). -/
theorem r25zcx_alg0 {U Q c K2 K42 l p B Y n6 n4 n42 : ℝ} (hU : 0 < U) (hQ : 0 < Q) (hB : 0 < B)
    (a : U * Q * Y = K2 * c) (hY : Y < 0) (f : U * Q * n42 = K42 * c) (hn42 : 0 < n42)
    (d : U * Q * n6 = B * U * p + K2 * l) (hn6 : n6 < 0)
    (e : U * Q * n4 = B * U * p + K42 * l) (hn4 : n4 < 0) : p < 0 := by
  have hUQ : 0 < U * Q := mul_pos hU hQ
  by_contra h; push Not at h
  have hBUp : 0 ≤ B * U * p := mul_nonneg (mul_nonneg hB.le hU.le) h
  have h6 : K2 * l < 0 := by
    have : U * Q * n6 < 0 := mul_neg_of_pos_of_neg hUQ hn6
    linarith
  have h4 : K42 * l < 0 := by
    have : U * Q * n4 < 0 := mul_neg_of_pos_of_neg hUQ hn4
    linarith
  have cK2 : K2 * c < 0 := by rw [← a]; exact mul_neg_of_pos_of_neg hUQ hY
  have cK42 : 0 < K42 * c := by rw [← f]; exact mul_pos hUQ hn42
  have K2n : 0 < K2 ^ 2 := by
    have : K2 ≠ 0 := by rintro rfl; simp at cK2
    positivity
  have K42n : 0 < K42 ^ 2 := by
    have : K42 ≠ 0 := by rintro rfl; simp at cK42
    positivity
  have p1 : 0 < (K2 * c) * (K2 * l) := mul_pos_of_neg_of_neg cK2 h6
  have p2 : (K42 * c) * (K42 * l) < 0 := mul_neg_of_pos_of_neg cK42 h4
  have q1 : (K2 * c) * (K2 * l) = (c * l) * K2 ^ 2 := by ring
  have q2 : (K42 * c) * (K42 * l) = (c * l) * K42 ^ 2 := by ring
  rw [q1] at p1; rw [q2] at p2
  have r1 : 0 < c * l := (mul_pos_iff_of_pos_right K2n).mp p1
  have r2 : c * l < 0 := by
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg hh K42n.le]
  linarith

section
variable (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫)

include F h4 h5 h25 h26 in
/-- Common data of the two cross lemmas: the Gram identity of every normal on vectors perpendicular to `u0`,
`z2 < z4`, `z6 = z4`, and the positivity of `U`, `Q`. -/
theorem r25zcx_data :
    0 < ⟪x 0 - x 3, x 0 - x 3⟫ ∧ 0 < ⟪x 4 - x 5, x 4 - x 5⟫ ∧
    (∀ (N : ℝ³) (w : ℝ³), ⟪w, x 0 - x 3⟫ = 0 →
      (⟪x 0 - x 3, x 0 - x 3⟫ * ⟪x 4 - x 5, x 4 - x 5⟫) * ⟪N, w⟫ =
        ⟪w, x 4 - x 5⟫ * ⟪x 0 - x 3, x 0 - x 3⟫ * ⟪N, x 4 - x 5⟫ +
          ⟪w, cross (x 0 - x 3) (x 4 - x 5)⟫ * ⟪N, cross (x 0 - x 3) (x 4 - x 5)⟫) ∧
    ⟪x 2, x 4 - x 5⟫ < ⟪x 4, x 4 - x 5⟫ ∧ ⟪x 6, x 4 - x 5⟫ = ⟪x 4, x 4 - x 5⟫ := by
  have e03 := offz_03 F h4 h5 h25 h26
  have hud : ⟪x 0 - x 3, x 4 - x 5⟫ = 0 := by simp only [inner_sub_left, inner_sub_right] at e03 ⊢; linarith
  refine ⟨real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide)),
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide)), ?_,
    r25z_lt4 F h4 h5 h25 h26 2 (by decide) (by decide), (offz_46 h4 h5).symm⟩
  intro N w hw
  have := congrArg (fun y => ⟪N, y⟫) (r25z_gram (x 0 - x 3) (x 4 - x 5) w)
  simp only [inner_add_right, real_inner_smul_right, hud, hw] at this
  linarith

include F h4 h5 h25 h26 in
/-- **`R25z`: `Y > 0` forces `016` to face `+d`** (`⟪N1, x 4 - x 5⟫ > 0`). -/
theorem r25zcx_N1 (hY : 0 < ⟪F.N 3, x 6 - x 2⟫) : 0 < ⟪F.N 1, x 4 - x 5⟫ := by
  obtain ⟨hU, hQ, hid, hz2, hz6⟩ := r25zcx_data F h4 h5 h25 h26
  have e45 := offz_45u F h4 h5 h25 h26
  set u := x 0 - x 3
  set d := x 4 - x 5
  set L := cross u d
  have w62 : ⟪x 6 - x 2, u⟫ = 0 := by rw [inner_sub_left]; linarith
  have w64 : ⟪x 6 - x 4, u⟫ = 0 := by rw [inner_sub_left]; linarith
  have w46 : ⟪x 4 - x 6, u⟫ = 0 := by rw [inner_sub_left]; linarith
  have w26 : ⟪x 2 - x 6, u⟫ = 0 := by rw [inner_sub_left]; linarith
  have hN3d : ⟪F.N 3, d⟫ = 0 := r25z_N3_d F
  have ea := hid (F.N 3) _ w62
  have eb := hid (F.N 3) _ w64
  have ec := hid (F.N 1) _ w46
  have ed := hid (F.N 1) _ w26
  have d64 : ⟪x 6 - x 4, d⟫ = 0 := by rw [inner_sub_left]; linarith
  have d46 : ⟪x 4 - x 6, d⟫ = 0 := by rw [inner_sub_left]; linarith
  have d26 : ⟪x 2 - x 6, d⟫ < 0 := by rw [inner_sub_left]; linarith
  have n64 : ⟪F.N 3, x 6 - x 4⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), sub_zero]; exact F.neg 3 6 (by decide)
  have n46 : ⟪F.N 1, x 4 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 6 (by decide), sub_zero]; exact F.neg 1 4 (by decide)
  have n26 : ⟪F.N 1, x 2 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 6 (by decide), sub_zero]; exact F.neg 1 2 (by decide)
  have l46 : ⟪x 4 - x 6, L⟫ = -⟪x 6 - x 4, L⟫ := by rw [← inner_neg_left]; congr 1; abel
  have l26 : ⟪x 2 - x 6, L⟫ = -⟪x 6 - x 2, L⟫ := by rw [← inner_neg_left]; congr 1; abel
  rw [d64, hN3d] at eb
  rw [d46, l46] at ec
  rw [l26] at ed
  rw [hN3d] at ea
  refine r25zcx_alg1 (U := ⟪u, u⟫) (Q := ⟪d, d⟫) (c := ⟪F.N 3, L⟫) (K2 := ⟪x 6 - x 2, L⟫) (K4 := ⟪x 6 - x 4, L⟫)
    (l := ⟪F.N 1, L⟫) (p := ⟪F.N 1, d⟫) (A := ⟪x 2 - x 6, d⟫) (Y := ⟪F.N 3, x 6 - x 2⟫) (n2 := ⟪F.N 1, x 2 - x 6⟫) (n4 := ⟪F.N 1, x 4 - x 6⟫)
    hU hQ d26 (by rw [ea]; ring) ?_ (by rw [ec]; ring) n46 (by rw [ed]; ring) n26 hY
  have := mul_neg_of_pos_of_neg (mul_pos hU hQ) n64
  rw [eb] at this; linarith

include F h4 h5 h25 h26 in
/-- **`R25z`: `Y < 0` forces `012` to face `-d`** (`⟪N0, x 4 - x 5⟫ < 0`). -/
theorem r25zcx_N0 (hY : ⟪F.N 3, x 6 - x 2⟫ < 0) : ⟪F.N 0, x 4 - x 5⟫ < 0 := by
  obtain ⟨hU, hQ, hid, hz2, hz6⟩ := r25zcx_data F h4 h5 h25 h26
  have e45 := offz_45u F h4 h5 h25 h26
  have e03 := offz_03 F h4 h5 h25 h26
  have g543 := offz_543 F h4 h5 h25 h26
  set u := x 0 - x 3
  set d := x 4 - x 5
  set L := cross u d
  have w62 : ⟪x 6 - x 2, u⟫ = 0 := by rw [inner_sub_left]; linarith
  have w42 : ⟪x 4 - x 2, u⟫ = 0 := by rw [inner_sub_left]; linarith
  have hN3d : ⟪F.N 3, d⟫ = 0 := r25z_N3_d F
  have ea := hid (F.N 3) _ w62
  have ef := hid (F.N 3) _ w42
  have ed := hid (F.N 0) _ w62
  have ee := hid (F.N 0) _ w42
  rw [hN3d] at ea ef
  have hB : 0 < ⟪x 4 - x 2, d⟫ := by rw [inner_sub_left]; linarith
  have hB' : ⟪x 6 - x 2, d⟫ = ⟪x 4 - x 2, d⟫ := by simp only [inner_sub_left]; linarith
  rw [hB'] at ed
  have n42 : 0 < ⟪F.N 3, x 4 - x 2⟫ := by
    rw [F.inner_sub, F.zero 3 4 (by decide), zero_sub]; linarith [F.neg 3 2 (by decide)]
  have n6 : ⟪F.N 0, x 6 - x 2⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), sub_zero]; exact F.neg 0 6 (by decide)
  have n4 : ⟪F.N 0, x 4 - x 2⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), sub_zero]; exact F.neg 0 4 (by decide)
  exact r25zcx_alg0 (U := ⟪u, u⟫) (Q := ⟪d, d⟫) (c := ⟪F.N 3, L⟫) (K2 := ⟪x 6 - x 2, L⟫) (K42 := ⟪x 4 - x 2, L⟫)
    (l := ⟪F.N 0, L⟫) (p := ⟪F.N 0, d⟫) (B := ⟪x 4 - x 2, d⟫) (Y := ⟪F.N 3, x 6 - x 2⟫) (n42 := ⟪F.N 3, x 4 - x 2⟫) (n6 := ⟪F.N 0, x 6 - x 2⟫)
    (n4 := ⟪F.N 0, x 4 - x 2⟫) hU hQ hB (by rw [ea]; ring) hY (by rw [ef]; ring) n42
    (by linarith [ed]) n6 (by linarith [ee]) n4

end

/-- **`R25zThin2`**: `R25zThin` without the two cross combinations. -/
def R25zThin2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 3, x 6 - x 2⟫ = 0 ∨ ⟪F.N 0, x 4 - x 5⟫ = 0 ∨ ⟪F.N 1, x 4 - x 5⟫ = 0 ∨
    ⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫ ∨
    (0 < ⟪F.N 3, x 6 - x 2⟫ ∧ (⟪x 2, x 4 - x 5⟫ = ⟪x 1, x 4 - x 5⟫ ∨ F.f 3 (x 2) = F.f 3 (x 1))) ∨
    (⟪F.N 3, x 6 - x 2⟫ < 0 ∧ F.f 3 (x 6) = F.f 3 (x 1))

/-- [PROVED] On the `R25z` premises, `R25zThin` implies `R25zThin2`. -/
theorem r25z_thin2_of_thin (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (h : R25zThin F) : R25zThin2 F := by
  unfold R25zThin at h
  unfold R25zThin2
  rcases h with h | h | h | h | ⟨hY, h | h | h⟩ | ⟨hY, h | h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hY, Or.inl h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hY, Or.inr h⟩))))
  · exact absurd (r25zcx_N1 F h4 h5 h25 h26 hY) (not_lt.mpr h.le)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hY, h⟩))))
  · exact absurd (r25zcx_N0 F h4 h5 h25 h26 hY) (not_lt.mpr h.le)

/-- [PROVED] **Region statement**: on the hole, on its `R25z` premises, `R25zThin2` holds. -/
theorem r25z_thin2_of_hole {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) : R25zThin2 F :=
  r25z_thin2_of_thin F h4 h5 h25 h26 (r25z_thin_of_hole hF h4 h5 hv2 h25 h26)

/-- [PROVED] The same for `sym24 F` (premises on `x ∘ π24`). -/
theorem r25z_thin2_of_hole_sym {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F)
    (h4 : ⟪(x ∘ Sym.pi24) 6 - (x ∘ Sym.pi24) 4, (x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0⟫ = 0)
    (h5 : ⟪(x ∘ Sym.pi24) 6 - (x ∘ Sym.pi24) 4, (x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0⟫ = 0)
    (hv2 : ⟪(x ∘ Sym.pi24) 5, (x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0⟫ ≤
      ⟪(x ∘ Sym.pi24) 2, (x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0⟫)
    (h25 : ⟪(x ∘ Sym.pi24) 2, (x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 3⟫ =
      ⟪(x ∘ Sym.pi24) 5, (x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 3⟫)
    (h26 : ⟪(x ∘ Sym.pi24) 2, (x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 3⟫ =
      ⟪(x ∘ Sym.pi24) 6, (x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 3⟫) : R25zThin2 (Sym.sym24 F) :=
  r25z_thin2_of_thin (Sym.sym24 F) h4 h5 h25 h26 (r25z_thin_of_hole_sym hF h4 h5 hv2 h25 h26)

end Minimality.T24.OSpec
