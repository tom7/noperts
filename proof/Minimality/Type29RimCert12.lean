module

public import Minimality.Type29RimCert

/-!
# Type 29: rim certificates from all twelve quadrilateral outlines
`quad_not_low` (type-free, for an `S0xFac`): if two facets `f, g` through the edge `pq` face down along `Y` and the
edges `pr`, `qr` lie in up facets, then `r, s` are not both weakly below `p, q`.
`rim_cert12_false`: the twelve-rim version of `rim_cert_false`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM Minimality.LexCell Minimality.GenQuad
open Minimality.ArcView
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts

namespace Minimality.H29.RimCerts12

/-! ### Step 1: the generic lemma -/

section generic
variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

theorem quad_not_low (F : S0xFac m S x) (hx : Function.Injective x) (Y : ℝ³) {p q r s : Fin n}
    {f g a1 a2 : Fin m} (hpq : p ≠ q)
    (hpf : p ∈ S f) (hqf : q ∈ S f) (hrf : r ∈ S f) (hsf : s ∉ S f)
    (hpg : p ∈ S g) (hqg : q ∈ S g) (hsg : s ∈ S g) (hrg : r ∉ S g)
    (h1p : p ∈ S a1) (h1r : r ∈ S a1) (h2q : q ∈ S a2) (h2r : r ∈ S a2)
    (hf : ⟪F.N f, Y⟫ < 0) (hg : ⟪F.N g, Y⟫ < 0) (h1 : 0 < ⟪F.N a1, Y⟫) (h2 : 0 < ⟪F.N a2, Y⟫) :
    ¬ (⟪x r, Y⟫ ≤ ⟪x p, Y⟫ ∧ ⟪x r, Y⟫ ≤ ⟪x q, Y⟫ ∧ ⟪x s, Y⟫ ≤ ⟪x p, Y⟫ ∧ ⟪x s, Y⟫ ≤ ⟪x q, Y⟫) := by
  rintro ⟨e1, e2, e3, e4⟩
  have dif : ∀ t i j, ⟪F.N t, x i - x j⟫ = F.f t (x i) - F.f t (x j) := fun t i j => F.inner_sub t i j
  have φ0 : F.f f (x s) < 0 := F.neg f s hsf
  have ρ0 : F.f g (x r) < 0 := F.neg g r hrg
  have fp : F.f f (x p) = 0 := F.zero f p hpf
  have fq : F.f f (x q) = 0 := F.zero f q hqf
  have fr : F.f f (x r) = 0 := F.zero f r hrf
  have gp : F.f g (x p) = 0 := F.zero g p hpg
  have gq : F.f g (x q) = 0 := F.zero g q hqg
  have gs : F.f g (x s) = 0 := F.zero g s hsg
  have ap : F.f a1 (x p) = 0 := F.zero a1 p h1p
  have ar : F.f a1 (x r) = 0 := F.zero a1 r h1r
  have bq : F.f a2 (x q) = 0 := F.zero a2 q h2q
  have br : F.f a2 (x r) = 0 := F.zero a2 r h2r
  have dne : x q - x p ≠ 0 := fun h => hpq (hx (sub_eq_zero.1 h)).symm
  -- the linear dependence
  have hdep : ¬ LinearIndependent ℝ ![Y, x q - x p, x r - x p, x s - x p] := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨c, hc, i0, hi0⟩ := hdep
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have hcf := congrArg (fun w => ⟪F.N f, w⟫) hc
  have hcg := congrArg (fun w => ⟪F.N g, w⟫) hc
  simp only [inner_add_right, real_inner_smul_right, dif, inner_zero_right] at hcf hcg
  rw [fp, fq, fr] at hcf
  rw [gp, gq, gs] at hcg
  have hc0 : c 0 ≠ 0 := by
    intro h0
    rw [h0] at hcf hcg hc
    have c3 : c 3 = 0 := by
      have : c 3 * F.f f (x s) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h φ0.ne
    have c2 : c 2 = 0 := by
      have : c 2 * F.f g (x r) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h ρ0.ne
    rw [c3, c2] at hc
    simp only [zero_smul, add_zero, zero_add] at hc
    have c1 : c 1 = 0 := by
      rcases smul_eq_zero.1 hc with h | h
      · exact h
      · exact absurd h dne
    apply hi0
    fin_cases i0 <;> simp_all
  set lq := -c 1 / c 0 with hlq
  set lr := -c 2 / c 0 with hlr
  set ls := -c 3 / c 0 with hls
  have hYeq : Y = lq • (x q - x p) + lr • (x r - x p) + ls • (x s - x p) := by
    have e1 : c 0 * lq = -c 1 := by rw [hlq]; field_simp
    have e2 : c 0 * lr = -c 2 := by rw [hlr]; field_simp
    have e3 : c 0 * ls = -c 3 := by rw [hls]; field_simp
    have : c 0 • Y = c 0 • (lq • (x q - x p) + lr • (x r - x p) + ls • (x s - x p)) := by
      simp only [smul_add, smul_smul, e1, e2, e3]
      have h' : c 0 • Y = -(c 1 • (x q - x p) + c 2 • (x r - x p) + c 3 • (x s - x p)) :=
        eq_neg_of_add_eq_zero_left (by rw [← hc]; abel)
      rw [h']
      module
    exact smul_right_injective _ hc0 this
  have hls0 : 0 < ls := by
    have e : ls * F.f f (x s) = ⟪F.N f, Y⟫ := by
      rw [hls]; field_simp; linarith
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg (neg_nonneg.2 hn) (neg_nonneg.2 φ0.le)]
  have hlr0 : 0 < lr := by
    have e : lr * F.f g (x r) = ⟪F.N g, Y⟫ := by
      rw [hlr]; field_simp; linarith
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg (neg_nonneg.2 hn) (neg_nonneg.2 ρ0.le)]
  have hY : ∀ w : ℝ³, ⟪w, Y⟫ = lq * ⟪w, x q - x p⟫ + lr * ⟪w, x r - x p⟫ + ls * ⟪w, x s - x p⟫ := by
    intro w
    conv_lhs => rw [hYeq]
    simp only [inner_add_right, real_inner_smul_right]
  have sil : ∀ (u : Fin m),
      0 = lq * (⟪F.N u, Y⟫ * (F.f f (x q) - F.f f (x p)) - ⟪F.N f, Y⟫ * (F.f u (x q) - F.f u (x p))) +
        lr * (⟪F.N u, Y⟫ * (F.f f (x r) - F.f f (x p)) - ⟪F.N f, Y⟫ * (F.f u (x r) - F.f u (x p))) +
        ls * (⟪F.N u, Y⟫ * (F.f f (x s) - F.f f (x p)) - ⟪F.N f, Y⟫ * (F.f u (x s) - F.f u (x p))) := by
    intro u
    have z : ⟪⟪F.N u, Y⟫ • F.N f - ⟪F.N f, Y⟫ • F.N u, Y⟫ = 0 := by
      simp only [inner_sub_left, real_inner_smul_left]; ring
    have := hY (⟪F.N u, Y⟫ • F.N f - ⟪F.N f, Y⟫ • F.N u)
    rw [z] at this
    simp only [inner_sub_left, real_inner_smul_left, dif] at this
    exact this
  have le_ := fun (u : Fin m) (i : Fin n) => F.le u i
  have hlq0 : lq ≤ 0 := by
    have s1 := sil a1
    rw [fp, fq, fr, ap, ar] at s1
    have l1 := le_ a1 q
    have l2 := le_ a1 s
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hn.le (mul_nonneg (neg_nonneg.2 hf.le) (neg_nonneg.2 l1)),
      mul_pos hls0 (mul_pos h1 (neg_pos.2 φ0)), mul_nonneg hls0.le (mul_nonneg (neg_nonneg.2 hf.le) (neg_nonneg.2 l2)),
      mul_pos hls0 (neg_pos.2 hf), mul_nonneg hn.le (neg_nonneg.2 l1)]
  have hA0 : 0 ≤ lq + lr + ls := by
    have s2 := sil a2
    rw [fp, fq, fr, bq, br] at s2
    have l1 := le_ a2 p
    have l2 := le_ a2 s
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg (neg_nonneg.2 hn.le) (mul_nonneg (neg_nonneg.2 hf.le) (neg_nonneg.2 l1)),
      mul_pos hls0 (mul_pos h2 (neg_pos.2 φ0)), mul_nonneg hls0.le (mul_nonneg (neg_nonneg.2 hf.le) (neg_nonneg.2 l2))]
  -- the final comparison
  have hYY : 0 < lq * (⟪x q, Y⟫ - ⟪x p, Y⟫) + lr * (⟪x r, Y⟫ - ⟪x p, Y⟫) + ls * (⟪x s, Y⟫ - ⟪x p, Y⟫) := by
    have hne : Y ≠ 0 := by
      intro h; rw [h, inner_zero_right] at hf; exact lt_irrefl _ hf
    have h0 := real_inner_self_pos.2 hne
    have := hY Y
    have cm : ∀ i, ⟪Y, x i⟫ = ⟪x i, Y⟫ := fun i => real_inner_comm (x i) Y
    simp only [inner_sub_right, cm] at this
    linarith
  rcases le_total ⟪x p, Y⟫ ⟪x q, Y⟫ with h | h
  · linarith [mul_nonneg (neg_nonneg.2 hlq0) (sub_nonneg.2 h), mul_nonneg hlr0.le (sub_nonneg.2 e1),
      mul_nonneg hls0.le (sub_nonneg.2 e3)]
  · linarith [mul_nonneg hA0 (sub_nonneg.2 h), mul_nonneg hlr0.le (sub_nonneg.2 e2),
      mul_nonneg hls0.le (sub_nonneg.2 e4)]
end generic

/-! ### Step 2: rows of the new rims -/

/-- The rim cycle `p r q s`. -/
def cyc4 (p q r s : Fin 7) : ZMod 4 → Fin 7 := ![p, q, r, s]

theorem cyc_inj {p q r s : Fin 7} (h : p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s ∧ r ≠ s) :
    Function.Injective (cyc4 p r q s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first | rfl | (exfalso; simp only [cyc4] at hab; simp_all [eq_comm])

theorem rim_rows_gen {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) (Y : ℝ³) {p q r s : Fin 7}
    {f g a1 a2 : Fin 9} {U D : Finset (Fin 9)}
    (hc : Function.Injective (cyc4 p r q s))
    (hud : S0xCycUD s0x_S29 (cyc4 p r q s) U D)
    (hmem : f ∈ D ∧ g ∈ D ∧ a1 ∈ U ∧ a2 ∈ U)
    (hinc : p ∈ s0x_S29 f ∧ q ∈ s0x_S29 f ∧ r ∈ s0x_S29 f ∧ s ∉ s0x_S29 f ∧
      p ∈ s0x_S29 g ∧ q ∈ s0x_S29 g ∧ s ∈ s0x_S29 g ∧ r ∉ s0x_S29 g ∧
      p ∈ s0x_S29 a1 ∧ r ∈ s0x_S29 a1 ∧ q ∈ s0x_S29 a2 ∧ r ∈ s0x_S29 a2)
    (hU : ∀ t ∈ U, 0 < ⟪(s0x_fac29 N.facets).N t, Y⟫) (hD : ∀ t ∈ D, ⟪(s0x_fac29 N.facets).N t, Y⟫ < 0) :
    ⟪x p, Y⟫ ≤ ⟪x r, Y⟫ ∧ ⟪x p, Y⟫ ≤ ⟪x s, Y⟫ ∧ ⟪x q, Y⟫ ≤ ⟪x r, Y⟫ ∧ ⟪x q, Y⟫ ≤ ⟪x s, Y⟫ := by
  obtain ⟨hfD, hgD, h1U, h2U⟩ := hmem
  obtain ⟨hpf, hqf, hrf, hsf, hpg, hqg, hsg, hrg, h1p, h1r, h2q, h2r⟩ := hinc
  have hpq : p ≠ q := fun h => by
    have := @hc 0 2 (by show p = q; exact h)
    exact absurd this (by decide)
  by_contra hcon
  refine hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj (lexAny_quad N hc hud Y 0 ?_ ?_ ?_ ?_))
  · intro t ht
    exact Or.inl (hU t ht)
  · intro t ht
    exact Or.inl (neg_pos.2 (hD t ht))
  · show ¬ (⟪x r, Y⟫ ≤ ⟪x p, Y⟫ ∧ ⟪x r, Y⟫ ≤ ⟪x q, Y⟫ ∧ ⟪x s, Y⟫ ≤ ⟪x p, Y⟫ ∧ ⟪x s, Y⟫ ≤ ⟪x q, Y⟫)
    exact quad_not_low (s0x_fac29 N.facets) N.inj Y hpq hpf hqf hrf hsf hpg hqg hsg hrg h1p h1r h2q h2r
      (hD f hfD) (hD g hgD) (hU a1 h1U) (hU a2 h2U)
  · exact hcon

theorem facing_neg {x : Fin 7 → ℝ³} (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {σ : Fin 9 → ℝ}
    {v : Fin 3 → ℝ} (hv : ConeS σ a b h c e k s t v) {i : Fin 9} (hσ : σ i = -1) :
    ⟪(s0x_fac29 N.facets).N i, Y N (v 0) (v 1) (v 2)⟫ < 0 := by
  rw [inner_Y, ff_eq L]
  have := sgnNeg hσ (hv i)
  nlinarith [stageG_D2pos N]

theorem facing_pos {x : Fin 7 → ℝ³} (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {σ : Fin 9 → ℝ}
    {v : Fin 3 → ℝ} (hv : ConeS σ a b h c e k s t v) {i : Fin 9} (hσ : σ i = 1) :
    0 < ⟪(s0x_fac29 N.facets).N i, Y N (v 0) (v 1) (v 2)⟫ := by
  rw [inner_Y, ff_eq L]
  have := sgnPos hσ (hv i)
  nlinarith [stageG_D2pos N]

theorem strict_gen {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {σ : Fin 9 → ℝ} {v : Fin 3 → ℝ} (hv : ConeS σ a b h c e k s t v)
    {p q r s' : Fin 7} {f g a1 a2 : Fin 9} {D : Finset (Fin 9)}
    (hσD : ∀ i ∈ D, σ i = -1) (hσU : ∀ i ∈ (univ \ D : Finset (Fin 9)), σ i = 1)
    (hc : Function.Injective (cyc4 p r q s'))
    (hud : S0xCycUD s0x_S29 (cyc4 p r q s') (univ \ D) D)
    (hmem : f ∈ D ∧ g ∈ D ∧ a1 ∈ (univ \ D : Finset (Fin 9)) ∧ a2 ∈ (univ \ D : Finset (Fin 9)))
    (hinc : p ∈ s0x_S29 f ∧ q ∈ s0x_S29 f ∧ r ∈ s0x_S29 f ∧ s' ∉ s0x_S29 f ∧
      p ∈ s0x_S29 g ∧ q ∈ s0x_S29 g ∧ s' ∈ s0x_S29 g ∧ r ∉ s0x_S29 g ∧
      p ∈ s0x_S29 a1 ∧ r ∈ s0x_S29 a1 ∧ q ∈ s0x_S29 a2 ∧ r ∈ s0x_S29 a2) :
    ⟪x p, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x r, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x p, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x s', Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x q, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x r, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x q, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x s', Y N (v 0) (v 1) (v 2)⟫ :=
  rim_rows_gen N hN _ hc hud hmem hinc (fun t ht => facing_pos N L hv (hσU t ht))
    (fun t ht => facing_neg N L hv (hσD t ht))

/-- Signs of the facings `f0..f8` on the twelve rim cones. -/
def rimSgn12 : Fin 12 → Fin 9 → ℝ :=
  ![rimSgn 0, rimSgn 1, rimSgn 2,
    ![-1, 1, 1, 1, -1, 1, 1, 1, 1], ![1, 1, -1, -1, 1, 1, 1, 1, 1], ![-1, 1, -1, 1, 1, 1, 1, 1, 1],
    ![-1, -1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, -1, 1, 1, 1, 1, -1], ![1, -1, 1, -1, 1, 1, 1, 1, 1],
    ![1, 1, 1, 1, -1, 1, -1, 1, 1], ![1, 1, 1, 1, 1, 1, -1, -1, 1], ![1, 1, 1, 1, 1, 1, 1, -1, -1]]

/-- The four rows of each rim. -/
def rimPair12 : Fin 12 → Fin 4 → Fin 7 × Fin 7 :=
  ![rimPair 0, rimPair 1, rimPair 2,
    ![(1, 0), (1, 4), (2, 0), (2, 4)], ![(0, 2), (0, 5), (3, 2), (3, 5)], ![(0, 1), (0, 3), (2, 1), (2, 3)],
    ![(0, 2), (0, 5), (1, 2), (1, 5)], ![(3, 0), (3, 6), (5, 0), (5, 6)], ![(0, 1), (0, 3), (5, 1), (5, 3)],
    ![(2, 1), (2, 3), (4, 1), (4, 3)], ![(3, 2), (3, 6), (4, 2), (4, 6)], ![(3, 4), (3, 5), (6, 4), (6, 5)]]

local macro "sgnD" : tactic =>
  `(tactic| (intro t ht; fin_cases t <;> first | (exfalso; revert ht; decide) | simp [rimSgn12]))

theorem strict3 {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {v : Fin 3 → ℝ} (hv : ConeS (rimSgn12 3) a b h c e k s t v) :
    ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 0, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 4, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 2, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 0, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 2, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 4, Y N (v 0) (v 1) (v 2)⟫ :=
  strict_gen N hN L hv (D := {0, 4}) (f := 0) (g := 4) (a1 := 1) (a2 := 2) (by sgnD) (by sgnD)
    (cyc_inj (by decide)) (by unfold S0xCycUD; intro i; fin_cases i <;> decide) (by decide) (by decide)

theorem strict4 {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {v : Fin 3 → ℝ} (hv : ConeS (rimSgn12 4) a b h c e k s t v) :
    ⟪x 0, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 2, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 0, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 2, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ :=
  strict_gen N hN L hv (D := {2, 3}) (f := 2) (g := 3) (a1 := 0) (a2 := 6) (by sgnD) (by sgnD)
    (cyc_inj (by decide)) (by unfold S0xCycUD; intro i; fin_cases i <;> decide) (by decide) (by decide)

theorem strict5 {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {v : Fin 3 → ℝ} (hv : ConeS (rimSgn12 5) a b h c e k s t v) :
    ⟪x 0, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 0, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 2, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 2, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ :=
  strict_gen N hN L hv (D := {0, 2}) (f := 0) (g := 2) (a1 := 1) (a2 := 4) (by sgnD) (by sgnD)
    (cyc_inj (by decide)) (by unfold S0xCycUD; intro i; fin_cases i <;> decide) (by decide) (by decide)

theorem strict6 {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {v : Fin 3 → ℝ} (hv : ConeS (rimSgn12 6) a b h c e k s t v) :
    ⟪x 0, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 2, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 0, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 2, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ :=
  strict_gen N hN L hv (D := {0, 1}) (f := 0) (g := 1) (a1 := 2) (a2 := 4) (by sgnD) (by sgnD)
    (cyc_inj (by decide)) (by unfold S0xCycUD; intro i; fin_cases i <;> decide) (by decide) (by decide)

theorem strict7 {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {v : Fin 3 → ℝ} (hv : ConeS (rimSgn12 7) a b h c e k s t v) :
    ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 0, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 6, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 0, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 6, Y N (v 0) (v 1) (v 2)⟫ :=
  strict_gen N hN L hv (D := {3, 8}) (f := 3) (g := 8) (a1 := 2) (a2 := 1) (by sgnD) (by sgnD)
    (cyc_inj (by decide)) (by unfold S0xCycUD; intro i; fin_cases i <;> decide) (by decide) (by decide)

theorem strict8 {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {v : Fin 3 → ℝ} (hv : ConeS (rimSgn12 8) a b h c e k s t v) :
    ⟪x 0, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 0, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ :=
  strict_gen N hN L hv (D := {1, 3}) (f := 1) (g := 3) (a1 := 0) (a2 := 5) (by sgnD) (by sgnD)
    (cyc_inj (by decide)) (by unfold S0xCycUD; intro i; fin_cases i <;> decide) (by decide) (by decide)

theorem strict9 {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {v : Fin 3 → ℝ} (hv : ConeS (rimSgn12 9) a b h c e k s t v) :
    ⟪x 2, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 2, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 4, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 4, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ :=
  strict_gen N hN L hv (D := {4, 6}) (f := 4) (g := 6) (a1 := 0) (a2 := 5) (by sgnD) (by sgnD)
    (cyc_inj (by decide)) (by unfold S0xCycUD; intro i; fin_cases i <;> decide) (by decide) (by decide)

theorem strict10 {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {v : Fin 3 → ℝ} (hv : ConeS (rimSgn12 10) a b h c e k s t v) :
    ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 2, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 6, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 4, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 2, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 4, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 6, Y N (v 0) (v 1) (v 2)⟫ :=
  strict_gen N hN L hv (D := {6, 7}) (f := 6) (g := 7) (a1 := 2) (a2 := 4) (by sgnD) (by sgnD)
    (cyc_inj (by decide)) (by unfold S0xCycUD; intro i; fin_cases i <;> decide) (by decide) (by decide)

theorem strict11 {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {v : Fin 3 → ℝ} (hv : ConeS (rimSgn12 11) a b h c e k s t v) :
    ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 4, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 6, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 4, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 6, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ :=
  strict_gen N hN L hv (D := {7, 8}) (f := 7) (g := 8) (a1 := 6) (a2 := 5) (by sgnD) (by sgnD)
    (cyc_inj (by decide)) (by unfold S0xCycUD; intro i; fin_cases i <;> decide) (by decide) (by decide)

theorem strict_rows12 {x : Fin 7 → ℝ³} (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0)
    (hb0 : 0 < N.b0) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (m : Fin 12) {v : Fin 3 → ℝ}
    (hv : ConeS (rimSgn12 m) a b h c e k s t v) (i : Fin 4) :
    ⟪x (rimPair12 m i).1, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x (rimPair12 m i).2, Y N (v 0) (v 1) (v 2)⟫ := by
  fin_cases m
  · exact strict_rows N hN ha2 hb0 L 0 (v := v) hv i
  · exact strict_rows N hN ha2 hb0 L 1 (v := v) hv i
  · exact strict_rows N hN ha2 hb0 L 2 (v := v) hv i
  · obtain ⟨r1, r2, r3, r4⟩ := strict3 N hN L hv
    fin_cases i
    exacts [r1, r2, r3, r4]
  · obtain ⟨r1, r2, r3, r4⟩ := strict4 N hN L hv
    fin_cases i
    exacts [r1, r2, r3, r4]
  · obtain ⟨r1, r2, r3, r4⟩ := strict5 N hN L hv
    fin_cases i
    exacts [r1, r2, r3, r4]
  · obtain ⟨r1, r2, r3, r4⟩ := strict6 N hN L hv
    fin_cases i
    exacts [r1, r2, r3, r4]
  · obtain ⟨r1, r2, r3, r4⟩ := strict7 N hN L hv
    fin_cases i
    exacts [r1, r2, r3, r4]
  · obtain ⟨r1, r2, r3, r4⟩ := strict8 N hN L hv
    fin_cases i
    exacts [r1, r2, r3, r4]
  · obtain ⟨r1, r2, r3, r4⟩ := strict9 N hN L hv
    fin_cases i
    exacts [r1, r2, r3, r4]
  · obtain ⟨r1, r2, r3, r4⟩ := strict10 N hN L hv
    fin_cases i
    exacts [r1, r2, r3, r4]
  · obtain ⟨r1, r2, r3, r4⟩ := strict11 N hN L hv
    fin_cases i
    exacts [r1, r2, r3, r4]

/-! ### Step 3: the certificate -/

/-- The total coefficient `k` of the `4 * 12` rows. -/
def rimSum12 (a b h c e k s t : ℝ) (V : Fin 12 → Fin 4 → Fin 3 → ℝ) (j : Fin 6) : ℝ :=
  ∑ m : Fin 12, ∑ i : Fin 4, rimRowC a b h c e k s t (rimPair12 m i) (V m i) j

/-- **The certificate with all twelve rims.** -/
def RimCertL12 (a b h c e k s t : ℝ) : Prop :=
  ∃ (V : Fin 12 → Fin 4 → Fin 3 → ℝ) (I : Fin 12 → Fin 3 → ℝ),
    (∀ m i, ConeW (rimSgn12 m) a b h c e k s t (V m i)) ∧
    (∀ m, ConeS (rimSgn12 m) a b h c e k s t (I m) ∨ ∀ i, V m i = 0) ∧
    0 ≤ rimSum12 a b h c e k s t V 0 ∧ 0 ≤ rimSum12 a b h c e k s t V 1 ∧ 0 ≤ rimSum12 a b h c e k s t V 2 ∧
    (0 < rimSum12 a b h c e k s t V 0 ∨ 0 < rimSum12 a b h c e k s t V 1 ∨ 0 < rimSum12 a b h c e k s t V 2) ∧
    rimSum12 a b h c e k s t V 3 ≤ 0 ∧ rimSum12 a b h c e k s t V 4 ≤ 0 ∧ rimSum12 a b h c e k s t V 5 ≤ 0

section geom12
variable {x : Fin 7 → ℝ³}

theorem weak_rows12 (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (m : Fin 12) {v I : Fin 3 → ℝ}
    (hI : ConeS (rimSgn12 m) a b h c e k s t I) (hv : ConeW (rimSgn12 m) a b h c e k s t v) (i : Fin 4) :
    ⟪x (rimPair12 m i).1, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x (rimPair12 m i).2, Y N (v 0) (v 1) (v 2)⟫ := by
  have key : ∀ ε : ℝ, 0 < ε →
      (⟪x (rimPair12 m i).1, Y N (v 0) (v 1) (v 2)⟫ - ⟪x (rimPair12 m i).2, Y N (v 0) (v 1) (v 2)⟫) +
      ε * (⟪x (rimPair12 m i).1, Y N (I 0) (I 1) (I 2)⟫ - ⟪x (rimPair12 m i).2, Y N (I 0) (I 1) (I 2)⟫) ≤ 0 := by
    intro ε hε
    have hS : ConeS (rimSgn12 m) a b h c e k s t (fun n => v n + ε * I n) := by
      intro j
      have h1 := hv j
      have h2 := hI j
      show 0 < rimSgn12 m j * ffp a b h c e k s t (v 0 + ε * I 0) (v 1 + ε * I 1) (v 2 + ε * I 2) j
      rw [ffp_lin]
      nlinarith [mul_pos hε h2]
    have := strict_rows12 N hN ha2 hb0 L m hS i
    simp only [Y_lin] at this
    linarith
  have := le_of_pert _ _ key
  linarith

/-- **rim_cert12_false**: a Nopert with OB6 has no sign certificate from the twelve quadrilateral rims. -/
theorem rim_cert12_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (hOB : OB6 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (R : RimCertL12 a b h c e k s t) : False := by
  obtain ⟨V, I, hVc, hI, d0, d1, d2, hd, o3, o4, o5⟩ := R
  have hrow : ∀ m i, lin6 (rimRowC a b h c e k s t (rimPair12 m i) (V m i)) ⟪x 3 - x 6, x 3 - x 6⟫
      ⟪x 4 - x 6, x 4 - x 6⟫ ⟪x 5 - x 6, x 5 - x 6⟫ ⟪x 3 - x 6, x 4 - x 6⟫ ⟪x 3 - x 6, x 5 - x 6⟫
      ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0 := by
    intro m i
    have hz : ⟪x (rimPair12 m i).1, Y N (V m i 0) (V m i 1) (V m i 2)⟫ ≤
        ⟪x (rimPair12 m i).2, Y N (V m i 0) (V m i 1) (V m i 2)⟫ := by
      rcases hI m with hs | h0
      · exact weak_rows12 N hN ha2 hb0 L m hs (hVc m i) i
      · have : V m i = 0 := h0 i
        rw [this]
        simp [Y]
    exact row_lin N L hz
  have inj : ∀ p : Fin 7, p ≠ 6 → 0 < ⟪x p - x 6, x p - x 6⟫ := fun p hp =>
    real_inner_self_pos.2 (sub_ne_zero.2 (fun h => hp (N.inj h)))
  obtain ⟨o1, o2, o3'⟩ := hOB
  refine cert_general_le (univ : Finset (Fin 12 × Fin 4))
    (fun z => rimRowC a b h c e k s t (rimPair12 z.1 z.2) (V z.1 z.2)) (fun _ => 1)
    (fun _ _ => zero_le_one) (fun z _ => hrow z.1 z.2) (inj 3 (by decide)) (inj 4 (by decide))
    (inj 5 (by decide)) o1 o2 o3' ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
  simp only [one_mul, Fintype.sum_prod_type] <;> assumption

end geom12

/-! ### The old certificate is a special case -/

theorem rimSgn12_cast (m : Fin 3) : rimSgn12 (Fin.castAdd 9 m) = rimSgn m := by
  fin_cases m <;> rfl

theorem rimPair12_cast (m : Fin 3) : rimPair12 (Fin.castAdd 9 m) = rimPair m := by
  fin_cases m <;> rfl

theorem rimRowC_zero (a b h c e k s t : ℝ) (pr : Fin 7 × Fin 7) (j : Fin 6) :
    rimRowC a b h c e k s t pr (0 : Fin 3 → ℝ) j = 0 := by
  fin_cases j <;> simp [rimRowC, lfc, fU, fB, fC]

theorem fin12_cases (P : Fin 12 → Prop) (h1 : ∀ m : Fin 3, P (Fin.castAdd 9 m))
    (h2 : ∀ m : Fin 9, P (Fin.natAdd 3 m)) : ∀ m, P m :=
  fun m => Fin.addCases (motive := fun m : Fin (3 + 9) => P m) h1 h2 m

theorem RimCertL12_of_RimCertL {a b h c e k s t : ℝ} (R : RimCertL a b h c e k s t) :
    RimCertL12 a b h c e k s t := by
  obtain ⟨V, I, hVc, hI, d0, d1, d2, hd, o3, o4, o5⟩ := R
  let V' : Fin 12 → Fin 4 → Fin 3 → ℝ := fun m =>
    Fin.addCases (m := 3) (n := 9) (fun m => V m) (fun _ => fun _ => 0) m
  let I' : Fin 12 → Fin 3 → ℝ := fun m =>
    Fin.addCases (m := 3) (n := 9) (fun m => I m) (fun _ => 0) m
  have hV'l : ∀ m : Fin 3, V' (Fin.castAdd 9 m) = V m := fun m => by simp [V']
  have hV'r : ∀ m : Fin 9, V' (Fin.natAdd 3 m) = fun _ => 0 := fun m => by simp [V']
  have hI'l : ∀ m : Fin 3, I' (Fin.castAdd 9 m) = I m := fun m => by simp [I']
  have hsum : ∀ j, rimSum12 a b h c e k s t V' j = rimSum a b h c e k s t V j := by
    intro j
    unfold rimSum12 rimSum
    have := Fin.sum_univ_add (a := 3) (b := 9)
      (fun m : Fin (3 + 9) => ∑ i : Fin 4, rimRowC a b h c e k s t (rimPair12 m i) (V' m i) j)
    refine this.trans ?_
    simp only [hV'l, hV'r, rimPair12_cast, rimRowC_zero]
    simp
  refine ⟨V', I', ?_, ?_, ?_⟩
  · refine fin12_cases (fun m => ∀ i, ConeW (rimSgn12 m) a b h c e k s t (V' m i)) ?_ ?_
    · intro m i
      rw [hV'l, rimSgn12_cast]; exact hVc m i
    · intro m i
      rw [hV'r]
      intro j
      fin_cases j <;> simp [ffp]
  · refine fin12_cases (fun m => ConeS (rimSgn12 m) a b h c e k s t (I' m) ∨ ∀ i, V' m i = 0) ?_ ?_
    · intro m
      rw [hI'l, rimSgn12_cast, hV'l]; exact hI m
    · intro m
      right
      intro i
      rw [hV'r]
  · simp only [hsum]
    exact ⟨d0, d1, d2, hd, o3, o4, o5⟩

/-! ### Step 4: wiring -/

/-- The certificate of `RimCertL12` for a solid. -/
def RimCert12 {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  RimCertL12 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

open Minimality.H29.Extent in
/-- The open statement `StageGOpen29N` with the extra hypothesis `¬ RimCert12 N` (it replaces `¬ RimCert N`). -/
def StageGOpen29P : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ RimCert12 N → False

open Minimality.H29.Extent in
theorem stageGOpen29N_of_P (hP : StageGOpen29P) : StageGOpen29N := by
  intro x N hI hS hA hW hC hT ht ha hR hE
  by_cases hX : RimCert12 N
  · have hD := hS.1.1.stageGDomain
    exact rim_cert12_false N hI hD.ha2 hD.hb0 hD.hOB (a := -N.a0) (b := N.b0) (h := N.h0) (c := -N.a2)
      (e := -N.b2) (k := N.h2) (s := N.s) (t := N.t) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hX
  · exact hP hI hS hA hW hC hT ht ha hR hE hX

end Minimality.H29.RimCerts12
