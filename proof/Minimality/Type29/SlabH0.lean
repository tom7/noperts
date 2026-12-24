module

public import Minimality.Type29.EdgeTies

@[expose] public section

/-!
# Type 29: the slab `1 < h0` is closed

By `slab_h0` a residual shape with `1 < h0` lies on `Stratum x 0 3 2 5 1`.  So `f = x 0 - x 3` is orthogonal to
`x 2 - x 1` and `x 5 - x 1`, and `x 0`, `x 3` have equal depth along every direction of the plane `125`.  ONE view closes
the whole stratum: the direction `w` common to the planes `125` and `023`,
`w = γ (x 2 - x 1) - M (x 5 - x 1) = a2 (x 0 - x 3) + (γ - a0) (x 2 - x 3)`, `γ = -g5 ≥ 0`, `M = a0 b2 - a2 b0 > 0`,
tilted towards `x 2 - x 1` and then towards `f`.  Along `w` the vertex `1` is strictly the highest rim vertex and `0` is just
above `3`.  The rim is `0 1 4 3` or `0 1 4 6 3`, according to the facing of `346`; for the second rim, `6` is strictly
below `4`.  No property of vertex `6` beyond the normal form is used (no `OB6`), and neither is `V < 0`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.SVC Minimality.SVCC Minimality.LexCell Minimality.H29
open Minimality.H29.StageG Minimality.EdgeTie

namespace Minimality.SlabH0

variable {x : Fin 7 → ℝ³}

/-- `M = a0 b2 - a2 b0` (the slack of vertex 1 at facet 023). -/
noncomputable def mm (N : NF29 x) : ℝ := N.a0 * N.b2 - N.a2 * N.b0

/-- The view direction: in the plane `125` and parallel to the facet `023`. -/
noncomputable def ww (N : NF29 x) : ℝ³ := (-g5 N) • (x 2 - x 1) - mm N • (x 5 - x 1)

private theorem ww_eq2 (N : NF29 x) : ww N = N.a2 • (x 0 - x 3) + (-g5 N - N.a0) • (x 2 - x 3) := by
  unfold ww mm g5
  rw [N.x0, N.x1, N.x2, N.x3, N.x5]; simp only [nfP]; module

private theorem ww_eq3 (N : NF29 x) : ww N = (-g5 N) • (x 2 - x 5) - (mm N + g5 N) • (x 5 - x 1) := by
  unfold ww; module

theorem key_third {y z b e d : ℝ³} (h : lexKey y b e d ≤ lexKey z b e d) (h0 : ⟪y, b⟫ = ⟪z, b⟫)
    (h1 : ⟪y, e⟫ = ⟪z, e⟫) : ⟪y, d⟫ ≤ ⟪z, d⟫ := by
  unfold lexKey at h
  rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨-, h | h⟩
  · exact absurd h (by rw [h0]; exact lt_irrefl _)
  · exact absurd h (by rw [h1]; exact lt_irrefl _)
  · exact h.2

/-! ### Facings at `w` -/

section Facings

variable (N : NF29 x)

private theorem mm_pos : 0 < mm N := N.hDD

private theorem mg_pos : 0 < mm N + g5 N := N.hDG5

theorem n0 : 0 < ⟪(s0x_fac29 N.facets).N 0, ww N⟫ := by
  have h1 := edge_zero (s0x_fac29 N.facets) 0 (i := 2) (j := 1) (by decide) (by decide)
  have h2 := edge_neg (s0x_fac29 N.facets) 0 (i := 5) (j := 1) (by decide) (by decide)
  rw [ww, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h1]
  nlinarith [mm_pos N]

private theorem n4 : 0 < ⟪(s0x_fac29 N.facets).N 4, ww N⟫ := by
  have h1 := edge_zero (s0x_fac29 N.facets) 4 (i := 2) (j := 1) (by decide) (by decide)
  have h2 := edge_neg (s0x_fac29 N.facets) 4 (i := 5) (j := 1) (by decide) (by decide)
  rw [ww, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h1]
  nlinarith [mm_pos N]

theorem n1 (hg : g5 N ≤ 0) : ⟪(s0x_fac29 N.facets).N 1, ww N⟫ ≤ 0 := by
  have h1 := edge_neg (s0x_fac29 N.facets) 1 (i := 2) (j := 1) (by decide) (by decide)
  have h2 := edge_zero (s0x_fac29 N.facets) 1 (i := 5) (j := 1) (by decide) (by decide)
  rw [ww, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h2]
  nlinarith

private theorem n5 (hg : g5 N ≤ 0) : ⟪(s0x_fac29 N.facets).N 5, ww N⟫ ≤ 0 := by
  have h1 := edge_neg (s0x_fac29 N.facets) 5 (i := 2) (j := 1) (by decide) (by decide)
  have h2 := edge_zero (s0x_fac29 N.facets) 5 (i := 5) (j := 1) (by decide) (by decide)
  rw [ww, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h2]
  nlinarith

theorem n2 : ⟪(s0x_fac29 N.facets).N 2, ww N⟫ = 0 := by
  have h1 := edge_zero (s0x_fac29 N.facets) 2 (i := 0) (j := 3) (by decide) (by decide)
  have h2 := edge_zero (s0x_fac29 N.facets) 2 (i := 2) (j := 3) (by decide) (by decide)
  rw [ww_eq2, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]; ring

private theorem n6 (ha2 : N.a2 < 0) : 0 < ⟪(s0x_fac29 N.facets).N 6, ww N⟫ := by
  have h1 := edge_neg (s0x_fac29 N.facets) 6 (i := 0) (j := 3) (by decide) (by decide)
  have h2 := edge_zero (s0x_fac29 N.facets) 6 (i := 2) (j := 3) (by decide) (by decide)
  rw [ww_eq2, inner_add_right, real_inner_smul_right, real_inner_smul_right, h2]
  nlinarith

theorem n3 (hg : g5 N ≤ 0) : ⟪(s0x_fac29 N.facets).N 3, ww N⟫ < 0 := by
  have h1 := edge_zero (s0x_fac29 N.facets) 3 (i := 0) (j := 3) (by decide) (by decide)
  have h2 := edge_neg (s0x_fac29 N.facets) 3 (i := 2) (j := 3) (by decide) (by decide)
  rw [ww_eq2, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1]
  nlinarith [N.ha0]

private theorem n8 (hg : g5 N ≤ 0) : ⟪(s0x_fac29 N.facets).N 8, ww N⟫ < 0 := by
  have h1 := edge_neg (s0x_fac29 N.facets) 8 (i := 2) (j := 5) (by decide) (by decide)
  have h2 := edge_pos (s0x_fac29 N.facets) 8 (i := 5) (j := 1) (by decide) (by decide)
  rw [ww_eq3, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith [mul_pos (mg_pos N) h2]

private theorem ww_ne (ha2 : N.a2 < 0) : ww N ≠ 0 := by
  intro h
  have := n6 N ha2
  rw [h, inner_zero_right] at this
  exact lt_irrefl _ this

end Facings

/-! ### Depths along `w` on the stratum -/

/-- Depths of the rim vertices along `w`, relative to vertex 1: `0` and `3` tie, `1` is highest. -/
structure Depths (N : NF29 x) : Prop where
  tie : ⟪x 0, ww N⟫ = ⟪x 3, ww N⟫
  h3 : ⟪x 3, ww N⟫ < ⟪x 1, ww N⟫
  h4 : ⟪x 4, ww N⟫ < ⟪x 1, ww N⟫
  h6 : ⟪x 6, ww N⟫ < ⟪x 1, ww N⟫
  h5 : ⟪x 5 - x 1, ww N⟫ < 0

private theorem depths (N : NF29 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (h0 : 1 < N.h0) (hg : g5 N ≤ 0)
    (h : Stratum x 0 3 2 5 1) : Depths N := by
  obtain ⟨e2, e5, c22, -, c52, -, -, -⟩ := h
  have hρ : 0 < -g5 N - N.a0 := by linarith [N.ha0]
  have y2 : ⟪x 2 - x 1, ww N⟫ ≤ 0 := by
    rw [ww_eq2, inner_add_right, real_inner_smul_right, real_inner_smul_right, e2]
    nlinarith
  have y5 : ⟪x 5 - x 1, ww N⟫ ≤ 0 := by
    rw [ww_eq2, inner_add_right, real_inner_smul_right, real_inner_smul_right, e5]
    nlinarith
  have hp : 0 < ⟪ww N, ww N⟫ := real_inner_self_pos.2 (ww_ne N ha2)
  have q1 : ⟪ww N, ww N⟫ = -g5 N * ⟪x 2 - x 1, ww N⟫ - mm N * ⟪x 5 - x 1, ww N⟫ := by
    have q (z : ℝ³) : ⟪ww N, z⟫ = -g5 N * ⟪x 2 - x 1, z⟫ - mm N * ⟪x 5 - x 1, z⟫ := by
      rw [ww, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    exact q _
  have y5' : ⟪x 5 - x 1, ww N⟫ < 0 := by
    by_contra hh
    push Not at hh
    linarith only [mm_pos N, mul_nonneg (mm_pos N).le hh,
      mul_nonneg (neg_nonneg.2 hg) (neg_nonneg.2 y2), hp, q1, hh, hg, y2]
  have yf : ⟪x 0 - x 3, ww N⟫ = 0 := by
    rw [ww, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, e2,
      real_inner_comm, e5]; ring
  have q2 : ⟪ww N, ww N⟫ = (-g5 N - N.a0) * ⟪x 2 - x 3, ww N⟫ := by
    have q (z : ℝ³) : ⟪ww N, z⟫ = N.a2 * ⟪x 0 - x 3, z⟫ + (-g5 N - N.a0) * ⟪x 2 - x 3, z⟫ := by
      rw [ww_eq2, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [q, yf]; ring
  have y23 : 0 < ⟪x 2 - x 3, ww N⟫ := by
    rw [q2] at hp
    exact (mul_pos_iff_of_pos_left hρ).1 hp
  have hh : ⟪x 3 - x 1, ww N⟫ < 0 := by
    have : x 3 - x 1 = (x 2 - x 1) - (x 2 - x 3) := by abel
    rw [this, inner_sub_left]; linarith
  have r0 : x 0 - x 3 = N.a0 • (x 4 - x 1) + N.b0 • (x 5 - x 1) + (N.h0 - 1) • (x 3 - x 1) := by
    rw [N.x0, N.x1, N.x4, N.x5, N.x3]; simp only [nfP]; module
  have r0' := congrArg (fun z => ⟪z, ww N⟫) r0
  simp only [inner_add_left, real_inner_smul_left] at r0'
  rw [yf] at r0'
  have y4 : ⟪x 4 - x 1, ww N⟫ < 0 := by
    by_contra hc
    push Not at hc
    linarith only [mul_nonneg (neg_pos.2 N.ha0).le hc, mul_pos hb0 (neg_pos.2 y5'),
      mul_pos (sub_pos.2 h0) (neg_pos.2 hh), r0', hc, hb0, y5', h0, hh]
  have r6 : x 6 - x 1 = N.s • (x 4 - x 1) + N.t • (x 5 - x 1) := by
    rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
  have y6 : ⟪x 6 - x 1, ww N⟫ < 0 := by
    rw [r6, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linarith only [mul_pos N.hs (neg_pos.2 y4), mul_pos N.ht (neg_pos.2 y5'), y4, y5']
  rw [inner_sub_left] at yf hh y4 y6
  exact ⟨by linarith, by linarith, by linarith, by linarith, y5'⟩

/-- If the facet `346` does not face away from `w`, then `6` is strictly below `4`. -/
private theorem depth64 (N : NF29 x) (ha2 : N.a2 < 0) (h0 : 1 < N.h0) (hg : g5 N ≤ 0) (d : Depths N)
    (h7 : 0 ≤ ⟪(s0x_fac29 N.facets).N 7, ww N⟫) :
    ⟪x 6, ww N⟫ < ⟪x 4, ww N⟫ := by
  have r : x 6 - x 4 = (N.s - 1) • (x 4 - x 1) + N.t • (x 5 - x 1) := by
    rw [N.x6, N.x1, N.x4, N.x5]; simp only [nfP]; module
  have hy4 : ⟪x 4 - x 1, ww N⟫ < 0 := by rw [inner_sub_left]; linarith [d.h4]
  have hy5 := d.h5
  suffices hδ : ⟪x 6 - x 4, ww N⟫ < 0 by rw [inner_sub_left] at hδ; linarith
  rcases le_or_gt 1 N.s with hs | hs
  · rw [r, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (neg_pos.2 hy4).le, mul_pos N.ht (neg_pos.2 hy5)]
  · -- `K w = -γ (Q - a2) (x 6 - x 4) + μ (x 5 - x 1) + γ h2 (1 - s) (x 0 - x 3)` with `μ ≥ 0`
    set K := (N.h0 - 1) * (1 - N.s) with hK
    set L := -g5 N * (N.h0 * N.a2 - N.h2 * N.a0 - N.a2) with hL
    set μ := K * (-g5 N * N.b2 - mm N) - -g5 N * N.h2 * (1 - N.s) * N.b0 + L * N.t with hμ
    have hKp : 0 < K := mul_pos (sub_pos.2 h0) (sub_pos.2 hs)
    have hLp : 0 ≤ L := mul_nonneg (neg_nonneg.2 hg) (by linarith [N.hF5])
    have e : K • ww N = (-L) • (x 6 - x 4) + μ • (x 5 - x 1) +
        (-g5 N * N.h2 * (1 - N.s)) • (x 0 - x 3) := by
      rw [hμ, hL, hK]
      unfold ww
      rw [N.x0, N.x1, N.x2, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have f1 : ⟪(s0x_fac29 N.facets).N 7, x 6 - x 4⟫ = 0 := edge_zero _ 7 (by decide) (by decide)
    have f2 : ⟪(s0x_fac29 N.facets).N 7, x 0 - x 3⟫ < 0 := edge_neg _ 7 (by decide) (by decide)
    have f3 : 0 < ⟪(s0x_fac29 N.facets).N 7, x 5 - x 1⟫ := by
      rw [facing_rev, facing_eq, slk15_7]; linarith only [mul_pos (stageG_D2pos N) (sub_pos.2 hs), hs]
    have hν : 0 ≤ -g5 N * N.h2 * (1 - N.s) :=
      mul_nonneg (mul_nonneg (neg_nonneg.2 hg) N.hh2.le) (sub_pos.2 hs).le
    have eN := congrArg (fun z => ⟪(s0x_fac29 N.facets).N 7, z⟫) e
    simp only [inner_add_right, real_inner_smul_right] at eN
    rw [f1] at eN
    have hμ0 : 0 ≤ μ := by
      by_contra hh
      push Not at hh
      linarith only [mul_nonneg hKp.le h7, mul_pos (neg_pos.2 hh) f3,
        mul_nonneg hν (neg_pos.2 f2).le, eN, hKp, h7, hh, f3, hν, f2]
    have eW := congrArg (fun z => ⟪z, ww N⟫) e
    simp only [inner_add_left, real_inner_smul_left] at eW
    have yf : ⟪x 0 - x 3, ww N⟫ = 0 := by rw [inner_sub_left]; linarith [d.tie]
    rw [yf] at eW
    have hp : 0 < ⟪ww N, ww N⟫ := real_inner_self_pos.2 (ww_ne N ha2)
    by_contra hh
    push Not at hh
    linarith only [mul_pos hKp hp, mul_nonneg hLp hh, mul_nonneg hμ0 (neg_pos.2 hy5).le, eW, hKp,
      hp, hLp, hh, hμ0, hy5]

/-! ### The two rims -/

/-- **The stratum is closed** for `1 < h0` and `g5 ≤ 0`: the view `w` gives a lexicographic leaf. -/
theorem stratum_closed (N : NF29 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (h0 : 1 < N.h0) (hg : g5 N ≤ 0)
    (h : Stratum x 0 3 2 5 1) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  have d := depths N ha2 hb0 h0 hg h
  have d64 := depth64 N ha2 h0 hg d
  obtain ⟨d0, d3, d4, d6, -⟩ := d
  have hf : ⟪x 3, x 0 - x 3⟫ < ⟪x 0, x 0 - x 3⟫ := forced_edge (N.inj.ne (by decide))
  have he : ⟪x 0, x 2 - x 1⟫ = ⟪x 3, x 2 - x 1⟫ := by
    have := h.1
    rw [real_inner_comm, inner_sub_left] at this; linarith
  -- `0` is strictly above `3` in the lexicographic order
  have k03 : ¬ lexKey (x 0) (ww N) (x 2 - x 1) (x 0 - x 3) ≤ lexKey (x 3) (ww N) (x 2 - x 1) (x 0 - x 3) :=
    fun hk => absurd (key_third hk d0 he) (not_le.2 hf)
  have l0 : LexPos3 ⟪(s0x_fac29 N.facets).N 0, ww N⟫ ⟪(s0x_fac29 N.facets).N 0, x 2 - x 1⟫
    ⟪(s0x_fac29 N.facets).N 0, x 0 - x 3⟫ := Or.inl (n0 N)
  have l4 : LexPos3 ⟪(s0x_fac29 N.facets).N 4, ww N⟫ ⟪(s0x_fac29 N.facets).N 4, x 2 - x 1⟫
    ⟪(s0x_fac29 N.facets).N 4, x 0 - x 3⟫ := Or.inl (n4 N)
  have l6 : LexPos3 ⟪(s0x_fac29 N.facets).N 6, ww N⟫ ⟪(s0x_fac29 N.facets).N 6, x 2 - x 1⟫
    ⟪(s0x_fac29 N.facets).N 6, x 0 - x 3⟫ := Or.inl (n6 N ha2)
  have l2 : LexPos3 ⟪(s0x_fac29 N.facets).N 2, ww N⟫ ⟪(s0x_fac29 N.facets).N 2, x 2 - x 1⟫
    ⟪(s0x_fac29 N.facets).N 2, x 0 - x 3⟫ := Or.inr ⟨n2 N, Or.inl (edge_pos _ 2 (by decide) (by decide))⟩
  have lneg : ∀ t, ⟪(s0x_fac29 N.facets).N t, ww N⟫ ≤ 0 → ⟪(s0x_fac29 N.facets).N t, x 2 - x 1⟫ < 0 →
      LexPos3 (-⟪(s0x_fac29 N.facets).N t, ww N⟫) (-⟪(s0x_fac29 N.facets).N t, x 2 - x 1⟫)
        (-⟪(s0x_fac29 N.facets).N t, x 0 - x 3⟫) := by
    intro t h1 h2
    rcases lt_or_eq_of_le h1 with h1 | h1
    · exact Or.inl (neg_pos.2 h1)
    · exact Or.inr ⟨by rw [h1, neg_zero], Or.inl (neg_pos.2 h2)⟩
  have l1 := lneg 1 (n1 N hg) (edge_neg _ 1 (by decide) (by decide))
  have l5 := lneg 5 (n5 N hg) (edge_neg _ 5 (by decide) (by decide))
  have l3 : LexPos3 (-⟪(s0x_fac29 N.facets).N 3, ww N⟫) (-⟪(s0x_fac29 N.facets).N 3, x 2 - x 1⟫)
    (-⟪(s0x_fac29 N.facets).N 3, x 0 - x 3⟫) := Or.inl (neg_pos.2 (n3 N hg))
  have l8 : LexPos3 (-⟪(s0x_fac29 N.facets).N 8, ww N⟫) (-⟪(s0x_fac29 N.facets).N 8, x 2 - x 1⟫)
    (-⟪(s0x_fac29 N.facets).N 8, x 0 - x 3⟫) := Or.inl (neg_pos.2 (n8 N hg))
  have f7 : ⟪(s0x_fac29 N.facets).N 7, x 0 - x 3⟫ < 0 := edge_neg _ 7 (by decide) (by decide)
  have h7 : LexPos3 (-⟪(s0x_fac29 N.facets).N 7, ww N⟫) (-⟪(s0x_fac29 N.facets).N 7, x 2 - x 1⟫)
      (-⟪(s0x_fac29 N.facets).N 7, x 0 - x 3⟫) ∨
      (0 ≤ ⟪(s0x_fac29 N.facets).N 7, ww N⟫ ∧
        LexPos3 ⟪(s0x_fac29 N.facets).N 7, ww N⟫ ⟪(s0x_fac29 N.facets).N 7, x 2 - x 1⟫
          ⟪(s0x_fac29 N.facets).N 7, x 0 - x 3⟫) := by
    rcases lt_trichotomy ⟪(s0x_fac29 N.facets).N 7, ww N⟫ 0 with k | k | k
    · exact Or.inl (Or.inl (neg_pos.2 k))
    · rcases lt_trichotomy ⟪(s0x_fac29 N.facets).N 7, x 2 - x 1⟫ 0 with q | q | q
      · exact Or.inl (Or.inr ⟨by rw [k, neg_zero], Or.inl (neg_pos.2 q)⟩)
      · exact Or.inl (Or.inr ⟨by rw [k, neg_zero], Or.inr ⟨by rw [q, neg_zero], neg_pos.2 f7⟩⟩)
      · exact Or.inr ⟨k.ge, Or.inr ⟨k, Or.inl q⟩⟩
    · exact Or.inr ⟨k.le, Or.inl k⟩
  rcases h7 with l7 | ⟨h7, l7⟩
  · -- rim `0 1 4 3`
    obtain ⟨i, j, l, r, hij, hjl, hlr, hr, hc⟩ := exists_sep (s0x_fac29 N.facets) hn (k := 4) (le_refl 4)
      (c := (![0, 1, 4, 3] : ZMod 4 → Fin 7))
      (by have h : Function.Injective (![0, 1, 4, 3] : Fin 4 → Fin 7) := by decide
          exact h) (U := {0, 2, 4, 6}) (Dn := {1, 3, 5, 7})
      (by unfold S0xCycUD; decide) (ww N) (x 2 - x 1) (x 0 - x 3)
      (by intro t ht
          fin_cases t <;> first | exact absurd ht (by decide) | assumption)
      (by intro t ht
          fin_cases t <;> first | exact absurd ht (by decide) | assumption)
    obtain ⟨rfl, rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3 := by omega
    rcases hc with hc | hc
    · have m : ⟪x 1, ww N⟫ ≤ ⟪x 0, ww N⟫ := key_base (key_of_not_clause hc).1
      linarith
    · exact k03 (key_of_not_clause hc).2.1
  · -- rim `0 1 4 6 3`
    have d64 := d64 h7
    obtain ⟨i, j, l, r, hij, hjl, hlr, hr, hc⟩ := exists_sep (s0x_fac29 N.facets) hn (k := 5) (by norm_num)
      (c := (![0, 1, 4, 6, 3] : ZMod 5 → Fin 7))
      (by have h : Function.Injective (![0, 1, 4, 6, 3] : Fin 5 → Fin 7) := by decide
          exact h) (U := {0, 2, 4, 7}) (Dn := {1, 3, 5, 8})
      (by unfold S0xCycUD; decide) (ww N) (x 2 - x 1) (x 0 - x 3)
      (by intro t ht
          fin_cases t <;> first | exact absurd ht (by decide) | assumption)
      (by intro t ht
          fin_cases t <;> first | exact absurd ht (by decide) | assumption)
    have k10 : ¬ lexKey (x 1) (ww N) (x 2 - x 1) (x 0 - x 3) ≤ lexKey (x 0) (ww N) (x 2 - x 1) (x 0 - x 3) :=
      fun hk => absurd (key_base hk) (not_le.2 (by linarith))
    have k14 : ¬ lexKey (x 1) (ww N) (x 2 - x 1) (x 0 - x 3) ≤ lexKey (x 4) (ww N) (x 2 - x 1) (x 0 - x 3) :=
      fun hk => absurd (key_base hk) (not_le.2 d4)
    have k46 : ¬ lexKey (x 4) (ww N) (x 2 - x 1) (x 0 - x 3) ≤ lexKey (x 6) (ww N) (x 2 - x 1) (x 0 - x 3) :=
      fun hk => absurd (key_base hk) (not_le.2 d64)
    have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
        (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
        (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
    rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    · rcases hc with hc | hc <;>
      · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
        first
          | exact k10 m1 | exact k14 m1 | exact k46 m2 | exact k46 m4 | exact k03 m2

/-- The second alternative of `slab_h0` also has `g5 < 0`. -/
private theorem g5_neg_of_h2 (N : NF29 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (h2 : 1 - N.a2 ≤ N.h2) : g5 N < 0 := by
  unfold g5
  nlinarith [mul_nonneg (neg_pos.2 N.ha0).le (sub_nonneg.2 h2),
    mul_pos (neg_pos.2 ha2) (by linarith [N.t345_0] : 0 < 1 - N.h0 - N.a0)]

/-- **The slab `1 < h0` is closed**: on the Stage G domain with no lex leaf, `h0 ≤ 1`. -/
theorem h0_le_one_of_noLex (N : NF29 x) (hD : StageGDomain N) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    N.h0 ≤ 1 := by
  by_contra h
  push Not at h
  obtain ⟨hS, hg⟩ := slab_h0 N hD h hn
  refine hn (stratum_closed N hD.ha2 hD.hb0 h ?_ hS)
  rcases hg with hg | ⟨-, hg⟩
  · exact hg
  · exact (g5_neg_of_h2 N hD.ha2 hD.hb0 hg).le

/-- **`h0 ≤ 1` is a hypothesis of type 29.** -/
theorem h0_le_one (N : NF29 x) (hN : IsFirstOrderNopert (Finset.univ.image x)) (hD : StageGDomain N) : N.h0 ≤ 1 :=
  h0_le_one_of_noLex N hD fun h => hN.2 (Minimality.Gen.lexAny_hasInwardMotion _ N.inj h)

end Minimality.SlabH0
