module

public import Minimality.Type29QuadViews

@[expose] public section

/-!
# Type 29: the region theorem of the exchange lemma (A172, part 2)

`ExchConcl x` is the conclusion of the exchange lemma (clauses `pos`, `neg`, `zero`);
`RegionExch` is the shape-only region (A172 (6)-(9) times `h`);  `region_false`: no Nopert in the region.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM Minimality.LexCell Minimality.GenQuad

namespace Minimality.H29.Exchange

variable {x : Fin 7 → ℝ³}

open StageG StageGL5 QuadView

/-- The conclusion of the exchange lemma, with `P = x 3 - x 4`. -/
structure ExchConcl (x : Fin 7 → ℝ³) : Prop where
  pos : 0 < ⟪x 5 - x 6, x 3 - x 4⟫ → ⟪x 0, x 3 - x 4⟫ ≤ ⟪x 5, x 3 - x 4⟫
  neg : ⟪x 5 - x 6, x 3 - x 4⟫ < 0 → ⟪x 2, x 3 - x 4⟫ ≤ ⟪x 0, x 3 - x 4⟫
  zero : ⟪x 5 - x 6, x 3 - x 4⟫ = 0 →
    ¬ (⟪x 5, x 3 - x 4⟫ < ⟪x 0, x 3 - x 4⟫ ∧ ⟪x 0, x 3 - x 4⟫ < ⟪x 2, x 3 - x 4⟫)

/-- Pure inequalities in the letters (A172 (6)-(9) multiplied by `h > 0`). -/
structure RegionExch (a b h c e k s t w : ℝ) : Prop where
  ha : h < a
  hM : b * k + h * e < a * e + b * c
  hk : h ≤ k
  hR : h < k * a - c * h
  h6 : 0 < t * (a - h) + b * (s - 1)
  wJ : e * (a - h) ≤ h * (1 + c - k) * w
  wD : 1 - b < h * w
  wE : e < k * w
  f2 : 0 < h * (a * e + b * c) + (b * (1 - k) + e * (1 - h)) * a + (a * (1 - k) - c * (1 - h)) * h * w
  f7 : 0 < t * (a - h) - (s - 1) * h * w
  f8 : 0 < (1 - t) * a + s * h * (w - 1)
  g1 : 0 < (1 - t) * (k * a - c * h) + s * h * ((k - h) * w - e - b)
  g2 : 0 ≤ t * (k * a - c * h) - (s - 1) * h * ((k - h) * w - e - b)

/-- The region theorem hypothesis on a normal form. -/
def RegionExchN (N : NF29 x) : Prop :=
  ∃ w, RegionExch (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t w

/-! ### Pure real lemmas -/

theorem l13a {a b h t s w xv yv zv vv : ℝ} (hh : 0 < h) (hb : 0 < b) (ht : 0 < t)
    (h6 : 0 < t * (a - h) + b * (s - 1)) (wD : 1 - b < h * w) (hxv : xv ≤ 0)
    (hz0 : -a * xv + b * yv + h * zv ≤ 0) (hzx : xv ≤ zv) (hvv : 0 < vv)
    (hvd : vv = h * zv - a * xv - h * w * yv) : 0 < (1 - s) * xv - t * yv := by
  have hy : yv < 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ b + h * w) hc]
  have hby : b * yv ≤ (a - h) * xv := by nlinarith [mul_nonneg hh.le (sub_nonneg.2 hzx)]
  by_contra hc
  push Not at hc
  rcases hxv.lt_or_eq with hlt | heq
  · nlinarith [mul_pos h6 (neg_pos.2 hlt), mul_nonneg ht.le (sub_nonneg.2 hby),
      mul_nonneg hb.le (neg_nonneg.2 hc)]
  · subst heq
    nlinarith [mul_pos ht (neg_pos.2 hy)]

theorem l13 {a h s t w uu ub uc bb uV bV vP xP yP bP cP PP : ℝ} (hh : 0 < h) (hw0 : 0 < w) (hs : 0 < s)
    (hS : 0 < s + t - 1) (ht : 0 < t) (ha : h < a) (hbb : 0 < bb) (hub : ub ≤ 0) (huc : uc ≤ 0)
    (f7 : 0 < t * (a - h) - (s - 1) * h * w) (f8 : 0 < (1 - t) * a + s * h * (w - 1))
    (hbV : 0 < bV)
    (hG1 : (s + t - 1) * uV = h * (s + t - 1) * uu + ((1 - t) * a + s * h * (w - 1)) * ub +
      (t * (a - h) - (s - 1) * h * w) * uc)
    (hvp : vP = uV - bV) (hPP : PP = uu - 2 * ub + bb) (hbP : bP = ub - bb)
    (hXP : (s + t - 1) * xP = -(1 - t) * bP - t * cP) (hYP : (s + t - 1) * yP = -s * bP + (s - 1) * cP)
    (hVP : vP = h * PP + (h - a) * xP - h * w * yP) (hcP : 0 ≤ cP) : 0 < yP := by
  by_contra hy
  push Not at hy
  have hb0 : bP < 0 := by rw [hbP]; linarith
  rcases le_or_gt 1 s with hs1 | hs1
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hcP, mul_pos hs (neg_pos.2 hb0),
      mul_nonneg hS.le (neg_nonneg.2 hy)]
  · have hbx : (1 - s) * xP - t * yP = bP := by
      apply mul_left_cancel₀ hS.ne'
      linear_combination (1 - s) * hXP - t * hYP
    have hxP : xP < 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg (sub_nonneg.2 hs1.le) hc, mul_nonneg ht.le (neg_nonneg.2 hy)]
    have hu : uV ≤ h * uu := by
      have : (s + t - 1) * uV ≤ (s + t - 1) * (h * uu) := by
        nlinarith [mul_nonneg f8.le (neg_nonneg.2 hub), mul_nonneg f7.le (neg_nonneg.2 huc)]
      exact le_of_mul_le_mul_left this hS
    have hhP : h * PP = h * uu - 2 * h * ub + h * bb := by rw [hPP]; ring
    nlinarith [mul_pos (sub_pos.2 ha) (neg_pos.2 hxP), mul_nonneg (mul_pos hh hw0).le (neg_nonneg.2 hy),
      mul_nonneg hh.le (neg_nonneg.2 hub), mul_pos hh hbb]

theorem f0_neg {a b h c e k w : ℝ} (hh : 0 < h) (hb : 0 < b) (hk : 0 < k) (he : 0 < e)
    (hR : h < k * a - c * h) (wE : e < k * w) :
    h * (a * e + b * c) - a * (b * k + h * e) - h * w * (k * a - c * h) < 0 := by
  have hN : 0 < k * a - c * h := by linarith
  have hH : 0 < b * k + h * e := by positivity
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hk.le hc, mul_pos hH hN, mul_pos (mul_pos hh hN) (sub_pos.2 wE)]

theorem scal_main {a b h c e k s t w uu ub uc bb xv yv zv vv uV bV vP xP yP bP cP PP q0V q0P q2P : ℝ}
    (hh : 0 < h) (hb : 0 < b) (he : 0 < e) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (R : RegionExch a b h c e k s t w)
    (hbb : 0 < bb) (hub : ub ≤ 0) (huc : uc ≤ 0) (hvv : 0 < vv)
    (r1 : q0V ≤ 0) (r2 : xv ≤ 0) (r4 : xv ≤ zv)
    (hq0V : q0V = -a * xv + b * yv + h * zv)
    (hvd : vv = h * zv - a * xv - h * w * yv)
    (hbV : bV = (1 - s) * xv - t * yv)
    (hG1 : (s + t - 1) * uV = h * (s + t - 1) * uu + ((1 - t) * a + s * h * (w - 1)) * ub +
      (t * (a - h) - (s - 1) * h * w) * uc)
    (hvp : vP = uV - bV) (hvz : vP = zv - xv) (hPP : PP = uu - 2 * ub + bb) (hbP : bP = ub - bb)
    (hXP : (s + t - 1) * xP = -(1 - t) * bP - t * cP) (hYP : (s + t - 1) * yP = -s * bP + (s - 1) * cP)
    (hVP : vP = h * PP + (h - a) * xP - h * w * yP)
    (hQ0 : q0P - yP = vP + (b - 1 + h * w) * yP)
    (hQ2 : (s + t - 1) * h * (q2P - q0P) = (s + t - 1) * (k - h) * vP -
      ((1 - t) * (k * a - c * h) + s * h * ((k - h) * w - e - b)) * bP -
      (t * (k * a - c * h) - (s - 1) * h * ((k - h) * w - e - b)) * cP)
    (e1 : 0 < cP → q0P ≤ yP) (e2 : cP < 0 → q2P ≤ q0P)
    (e3 : cP = 0 → ¬ (yP < q0P ∧ q0P < q2P)) : False := by
  have hS : 0 < s + t - 1 := by linarith
  have hk0 : 0 < k := lt_of_lt_of_le hh R.hk
  have hw0 : 0 < w := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg hk0.le (neg_nonneg.2 hc), R.wE]
  have hbV0 : 0 < bV := by
    have hz0 : -a * xv + b * yv + h * zv ≤ 0 := by linarith
    rw [hbV]
    exact l13a hh hb ht R.h6 R.wD r2 hz0 r4 hvv hvd
  have hy : 0 ≤ cP → 0 < yP := fun hc =>
    l13 hh hw0 hs hS ht R.ha hbb hub huc R.f7 R.f8 hbV0 hG1 hvp hPP hbP hXP hYP hVP hc
  have hb0 : bP < 0 := by rw [hbP]; linarith
  have hvP0 : 0 ≤ vP := by rw [hvz]; linarith
  have hbw : 0 < b - 1 + h * w := by linarith [R.wD]
  have h15 : 0 ≤ cP → yP < q0P := fun hc => by
    have := hy hc
    linarith [mul_pos hbw this]
  have h16 : cP ≤ 0 → q0P < q2P := fun hc => by
    have hpos : 0 < (s + t - 1) * h * (q2P - q0P) := by
      rw [hQ2]
      linarith [mul_nonneg hS.le (mul_nonneg (sub_nonneg.2 R.hk) hvP0), mul_pos R.g1 (neg_pos.2 hb0),
        mul_nonneg R.g2 (neg_nonneg.2 hc)]
    have hSh : 0 < (s + t - 1) * h := mul_pos hS hh
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hSh.le (sub_nonneg.2 hn)]
  rcases lt_trichotomy cP 0 with hc | hc | hc
  · have := e2 hc
    have := h16 hc.le
    linarith
  · exact e3 hc ⟨h15 hc.ge, h16 hc.le⟩
  · have := e1 hc
    have := h15 hc.le
    linarith


/-! ### The vector part -/

set_option hygiene false in
local macro "gexp" : tactic =>
  `(tactic| simp only [hU, hB, hC, hP, hV, hq0, hq2, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
    cYX, cZX, cZY])

theorem region_core {X Y Z U B C P V q0 q2 : ℝ³} {a b h c e k s t w : ℝ}
    (hU : U = Z - s • X - t • Y) (hB : B = X - s • X - t • Y) (hC : C = Y - s • X - t • Y)
    (hP : P = Z - X) (hV : V = h • Z - a • X - (h * w) • Y)
    (hq0 : q0 = (-a) • X + b • Y + h • Z) (hq2 : q2 = (-c) • X + (-e) • Y + k • Z)
    (hh : 0 < h) (hb : 0 < b) (he : 0 < e) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (R : RegionExch a b h c e k s t w)
    (hub : ⟪U, B⟫ ≤ 0) (huc : ⟪U, C⟫ ≤ 0) (hbb : 0 < ⟪B, B⟫) (hvv : 0 < ⟪V, V⟫)
    (r1 : ⟪q0, V⟫ ≤ 0) (r2 : ⟪X, V⟫ ≤ 0) (r4 : ⟪X, V⟫ ≤ ⟪Z, V⟫)
    (e1 : 0 < ⟪C, P⟫ → ⟪q0, P⟫ ≤ ⟪Y, P⟫) (e2 : ⟪C, P⟫ < 0 → ⟪q2, P⟫ ≤ ⟪q0, P⟫)
    (e3 : ⟪C, P⟫ = 0 → ¬ (⟪Y, P⟫ < ⟪q0, P⟫ ∧ ⟪q0, P⟫ < ⟪q2, P⟫)) : False := by
  have cYX : ⟪Y, X⟫ = ⟪X, Y⟫ := real_inner_comm _ _
  have cZX : ⟪Z, X⟫ = ⟪X, Z⟫ := real_inner_comm _ _
  have cZY : ⟪Z, Y⟫ = ⟪Y, Z⟫ := real_inner_comm _ _
  have hq0V : ⟪q0, V⟫ = -a * ⟪X, V⟫ + b * ⟪Y, V⟫ + h * ⟪Z, V⟫ := by gexp; ring
  have hvd : ⟪V, V⟫ = h * ⟪Z, V⟫ - a * ⟪X, V⟫ - h * w * ⟪Y, V⟫ := by gexp; ring
  have hbV : ⟪B, V⟫ = (1 - s) * ⟪X, V⟫ - t * ⟪Y, V⟫ := by gexp; ring
  have hG1 : (s + t - 1) * ⟪U, V⟫ = h * (s + t - 1) * ⟪U, U⟫ + ((1 - t) * a + s * h * (w - 1)) * ⟪U, B⟫ +
      (t * (a - h) - (s - 1) * h * w) * ⟪U, C⟫ := by gexp; ring
  have hvp : ⟪V, P⟫ = ⟪U, V⟫ - ⟪B, V⟫ := by gexp; ring
  have hvz : ⟪V, P⟫ = ⟪Z, V⟫ - ⟪X, V⟫ := by gexp <;> ring
  have hPP : ⟪P, P⟫ = ⟪U, U⟫ - 2 * ⟪U, B⟫ + ⟪B, B⟫ := by gexp; ring
  have hbP : ⟪B, P⟫ = ⟪U, B⟫ - ⟪B, B⟫ := by gexp; ring
  have hXP : (s + t - 1) * ⟪X, P⟫ = -(1 - t) * ⟪B, P⟫ - t * ⟪C, P⟫ := by gexp; ring
  have hYP : (s + t - 1) * ⟪Y, P⟫ = -s * ⟪B, P⟫ + (s - 1) * ⟪C, P⟫ := by gexp; ring
  have hVP : ⟪V, P⟫ = h * ⟪P, P⟫ + (h - a) * ⟪X, P⟫ - h * w * ⟪Y, P⟫ := by gexp; ring
  have hQ0 : ⟪q0, P⟫ - ⟪Y, P⟫ = ⟪V, P⟫ + (b - 1 + h * w) * ⟪Y, P⟫ := by gexp; ring
  have hQ2 : (s + t - 1) * h * (⟪q2, P⟫ - ⟪q0, P⟫) = (s + t - 1) * (k - h) * ⟪V, P⟫ -
      ((1 - t) * (k * a - c * h) + s * h * ((k - h) * w - e - b)) * ⟪B, P⟫ -
      (t * (k * a - c * h) - (s - 1) * h * ((k - h) * w - e - b)) * ⟪C, P⟫ := by gexp; ring
  exact scal_main hh hb he hs ht hst R hbb hub huc hvv r1 r2 r4 hq0V hvd hbV hG1 hvp hvz hPP hbP hXP hYP hVP
    hQ0 hQ2 e1 e2 e3

/-! ### The region theorem -/

theorem region_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (hb0 : 0 < N.b0)
    (hE : ExchConcl x)
    (hR : ∃ w, RegionExch (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t w) : False := by
  obtain ⟨w, R⟩ := hR
  have hh := N.hh0
  have hk0 := N.hh2
  have he : 0 < -N.b2 := neg_pos.2 N.hb2
  have hst := N.hst
  obtain ⟨V, hV⟩ : ∃ V : ℝ³, V = N.h0 • (x 3 - x 1) - (-N.a0) • (x 4 - x 1) - (N.h0 * w) • (x 5 - x 1) :=
    ⟨_, rfl⟩
  have hYv : Y N N.a0 (-(N.h0 * w)) N.h0 = -V := by
    simp only [Y, hV]; module
  -- facing signs at W
  have f0 : Dn N N.a0 (-(N.h0 * w)) N.h0 (x 0 - x 2) 0 :=
    Or.inl (by rw [ff_0]; linarith [f0_neg (c := -N.a2) (e := -N.b2) hh hb0 hk0 he R.hR R.wE])
  have f1 : Up N N.a0 (-(N.h0 * w)) N.h0 (x 0 - x 2) 1 :=
    Or.inr ⟨by rw [ff_1]; ring, facet_gt (by decide) (by decide)⟩
  have f2 : Dn N N.a0 (-(N.h0 * w)) N.h0 (x 0 - x 2) 2 :=
    Or.inl (by rw [ff_2]; linarith [R.f2])
  have f3 : Up N N.a0 (-(N.h0 * w)) N.h0 (x 0 - x 2) 3 :=
    Or.inl (by rw [ff_3]; nlinarith [mul_pos (by linarith [R.ha] : 0 < -N.a0) (sub_pos.2 R.wD)])
  have f4 : Dn N N.a0 (-(N.h0 * w)) N.h0 (x 0 - x 2) 4 :=
    Or.inl (by rw [ff_4]; nlinarith [mul_pos hh (sub_pos.2 R.wE)])
  have f6 : Dn N N.a0 (-(N.h0 * w)) N.h0 (x 0 - x 2) 6 := by
    have hle : ff N N.a0 (-(N.h0 * w)) N.h0 6 ≤ 0 := by rw [ff_6]; linarith [R.wJ]
    rcases lt_or_eq_of_le hle with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, facet_lt (by decide) (by decide)⟩
  have f7 : Up N N.a0 (-(N.h0 * w)) N.h0 (x 0 - x 2) 7 :=
    Or.inl (by rw [ff_7]; linarith [R.f7])
  have f8 : Up N N.a0 (-(N.h0 * w)) N.h0 (x 0 - x 2) 8 :=
    Or.inl (by rw [ff_8]; linarith [R.f8])
  have rows := rows0143 N hN hb0 (x 0 - x 2) hh f0 f1 f2 f3 f4 f6 f7 f8
  rw [hYv] at rows
  simp only [inner_neg_right] at rows
  obtain ⟨R1, R2, R3, R4⟩ := rows
  -- V is nonzero
  have hne : V ≠ 0 := by
    intro h0
    have h5 := inner_Y N N.a0 (-(N.h0 * w)) N.h0 5
    rw [hYv, h0, neg_zero, inner_zero_right, ff_5] at h5
    exact absurd h5.symm (mul_pos (stageG_D2pos N) hh).ne'
  have hvv : 0 < ⟪V, V⟫ := real_inner_self_pos.2 hne
  have hB0 : x 4 - x 6 ≠ 0 := sub_ne_zero.2 (fun h => absurd (N.inj h) (by decide))
  have hbb : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 hB0
  have hU : x 3 - x 6 = (x 3 - x 1) - N.s • (x 4 - x 1) - N.t • (x 5 - x 1) := by nf29_vec N
  have hB : x 4 - x 6 = (x 4 - x 1) - N.s • (x 4 - x 1) - N.t • (x 5 - x 1) := by nf29_vec N
  have hC : x 5 - x 6 = (x 5 - x 1) - N.s • (x 4 - x 1) - N.t • (x 5 - x 1) := by nf29_vec N
  have hP : x 3 - x 4 = (x 3 - x 1) - (x 4 - x 1) := by abel
  have hq0 : x 0 - x 1 = (-(-N.a0)) • (x 4 - x 1) + N.b0 • (x 5 - x 1) + N.h0 • (x 3 - x 1) := by nf29_vec N
  have hq2 : x 2 - x 1 = (-(-N.a2)) • (x 4 - x 1) + (-(-N.b2)) • (x 5 - x 1) + N.h2 • (x 3 - x 1) := by
    nf29_vec N
  refine region_core hU hB hC hP hV hq0 hq2 hh hb0 he N.hs N.ht hst R hOB.1 hOB.2.1 hbb hvv ?_ ?_ ?_ ?_ ?_ ?_
  · rw [inner_sub_left]; linarith
  · rw [inner_sub_left]; linarith
  · rw [inner_sub_left, inner_sub_left]; linarith
  · intro h
    have := hE.pos h
    rw [inner_sub_left, inner_sub_left]; linarith
  · intro h
    have := hE.neg h
    rw [inner_sub_left, inner_sub_left]; linarith
  · intro h hc
    refine hE.zero h ⟨?_, ?_⟩
    · simp only [inner_sub_left] at hc; linarith [hc.1]
    · simp only [inner_sub_left] at hc; linarith [hc.2]

/-! ### Satisfiability -/

example : RegionExch 3 1 (1 / 2) 2 (1 / 2) 1 2 (1 / 3) (5 / 4) := by
  constructor <;> norm_num

example : RegionExch 3 1 (1 / 2) 2 (1 / 2) 1 2 (3 / 5) 2 := by
  constructor <;> norm_num

end Minimality.H29.Exchange
