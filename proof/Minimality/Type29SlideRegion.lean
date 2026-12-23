module

public import Minimality.Type29Arc6Rows
public import Minimality.Type29SlidePerp
public import Minimality.Type29PerpRim
public import Minimality.Type29SlabTlt

/-!
# Type 29, the perpendicular to edge 15 on the slide: the region
`RegionSlidePerp N`: facing signs at the views 015/124, 015/234, 035/234 and `x5 - x6`, and one shape inequality.  `region_false`: no
Nopert there.  `stageGOpen29L_of_M`: the open statement of type 29 gets the hypothesis `¬ RegionSlidePerp N`.
Steps: rows of the four 4-rims (`rowsP`, `rowsQ`, `rowsT`, `rowsC`), the 5-rim at the perpendicular (`perp_z3_nonpos`), the metric link
(`slide_link`), the scalar core (`slide_scalar`).  Hand proof: consult answer A169 (Astra).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM Minimality.LexCell Minimality.GenQuad
open Minimality.ArcView
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5

namespace Minimality.H29.SlidePerp

section link
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma chart_eq (s t r w : ℝ) (hS : s + t - 1 ≠ 0) :
    uf s t r w - (1 + uf s t r w + vf s t r w) * s = -r ∧
    vf s t r w - (1 + uf s t r w + vf s t r w) * t = -w := by
  unfold uf vf; constructor <;> field_simp <;> ring

lemma chart_vec (X Y Z : V) (s t r w : ℝ) (hS : s + t - 1 ≠ 0) :
    Z - r • X - w • Y = (Z - (s • X + t • Y)) + uf s t r w • (X - (s • X + t • Y))
      + vf s t r w • (Y - (s • X + t • Y)) := by
  obtain ⟨h1, h2⟩ := chart_eq s t r w hS
  have key : (Z - (s • X + t • Y)) + uf s t r w • (X - (s • X + t • Y))
      + vf s t r w • (Y - (s • X + t • Y)) - (Z - r • X - w • Y)
      = (uf s t r w - (1 + uf s t r w + vf s t r w) * s + r) • X
        + (vf s t r w - (1 + uf s t r w + vf s t r w) * t + w) • Y := by module
  rw [show uf s t r w - (1 + uf s t r w + vf s t r w) * s + r = 0 by linarith,
    show vf s t r w - (1 + uf s t r w + vf s t r w) * t + w = 0 by linarith] at key
  simp only [zero_smul, add_zero] at key
  exact (sub_eq_zero.1 key).symm

/-- The metric link: the depth data at `W = V(A,w0)`, `T = V(R,J R)` and the row at `C` give `False`. -/
theorem slide_link (X Y Z : V) (s t c k e g A R w0 : ℝ)
    (hs : 1 < s) (ht1 : t < 1) (hg0 : 0 < g) (hk : 0 < k) (hL : k < 1 + c) (hc : 0 < c)
    (heg : e = g * (1 + c - k)) (hg : g * (s - 1) < t) (hAk : 1 + c < k * A) (hAR : A < R)
    (hw0 : g * (1 + c - k) / k ≤ w0) (hw1 : w0 ≤ g * (A - 1))
    (huP : 0 < uf s t A (g * (1 + c - k) / k))
    (hOB1 : ⟪Z - (s • X + t • Y), X - (s • X + t • Y)⟫ ≤ 0)
    (hOB2 : ⟪Z - (s • X + t • Y), Y - (s • X + t • Y)⟫ ≤ 0)
    (hOB3 : ⟪X - (s • X + t • Y), Y - (s • X + t • Y)⟫ ≤ 0)
    (hW5 : ⟪Y, Z - A • X - w0 • Y⟫ = 0) (hW3 : ⟪Z, Z - A • X - w0 • Y⟫ ≤ 0)
    (hWW : 0 < ⟪Z, Z - A • X - w0 • Y⟫ - A * ⟪X, Z - A • X - w0 • Y⟫ - w0 * ⟪Y, Z - A • X - w0 • Y⟫)
    (hT : ⟪X, Z - R • X - (g * (R - 1)) • Y⟫ ≤ ⟪Z, Z - R • X - (g * (R - 1)) • Y⟫)
    (hrow : 0 ≤ ⟪k • Z - c • X - e • Y, Y - (s • X + t • Y)⟫)
    (h3 : s * uf s t A (g * (A - 1)) * (1 + Fval (nf s t c k (g * (1 + c - k) / k))
        (vf s t A (g * (1 + c - k) / k)) (vf s t R (g * (R - 1))))
      < (s - 1) * uf s t R (g * (R - 1))) : False := by
  have hS : 0 < s + t - 1 := by
    have : 0 < t := by nlinarith
    linarith
  have hSne : s + t - 1 ≠ 0 := hS.ne'
  have hA0 : 0 < A := by
    by_contra hn; push Not at hn; nlinarith
  set E := g * (1 + c - k) / k with hE
  set U := Z - (s • X + t • Y) with hU
  set B := X - (s • X + t • Y) with hB
  set C := Y - (s • X + t • Y) with hC
  set W := Z - A • X - w0 • Y with hWd
  set T := Z - R • X - (g * (R - 1)) • Y with hTd
  have hWv : W = U + uf s t A w0 • B + vf s t A w0 • C := chart_vec X Y Z s t A w0 hSne
  have hTv : T = U + uf s t R (g * (R - 1)) • B + vf s t R (g * (R - 1)) • C :=
    chart_vec X Y Z s t R _ hSne
  have hxv : k • Z - c • X - e • Y = k • (U + uf s t (c / k) E • B + vf s t (c / k) E • C) := by
    rw [← chart_vec X Y Z s t (c / k) E hSne]
    have e1 : k * (c / k) = c := by field_simp
    have e2 : k * E = e := by rw [hE, heg]; field_simp
    have key : k • (Z - (c / k) • X - E • Y) - (k • Z - c • X - e • Y)
        = (c - k * (c / k)) • X + (e - k * E) • Y := by module
    rw [show c - k * (c / k) = 0 by linarith, show e - k * E = 0 by linarith] at key
    simp only [zero_smul, add_zero] at key
    exact (sub_eq_zero.1 key).symm
  have hmf : mf s t c k E = uf s t (c / k) E := rfl
  have hnf : nf s t c k E = vf s t (c / k) E := rfl
  -- inner product atoms
  have cUB : ⟪B, U⟫ = ⟪U, B⟫ := real_inner_comm _ _
  have cUC : ⟪C, U⟫ = ⟪U, C⟫ := real_inner_comm _ _
  have cBC : ⟪C, B⟫ = ⟪B, C⟫ := real_inner_comm _ _
  have BW : ⟪B, W⟫ = ⟪X, W⟫ - s * ⟪X, W⟫ - t * ⟪Y, W⟫ := by
    simp only [hB, inner_sub_left, inner_add_left, real_inner_smul_left]; try ring
  have CW : ⟪C, W⟫ = ⟪Y, W⟫ - s * ⟪X, W⟫ - t * ⟪Y, W⟫ := by
    simp only [hC, inner_sub_left, inner_add_left, real_inner_smul_left]; try ring
  have UW : ⟪U, W⟫ = ⟪Z, W⟫ - s * ⟪X, W⟫ - t * ⟪Y, W⟫ := by
    simp only [hU, inner_sub_left, inner_add_left, real_inner_smul_left]; try ring
  have BWe : ⟪B, W⟫ = ⟪B, U⟫ + uf s t A w0 * ⟪B, B⟫ + vf s t A w0 * ⟪B, C⟫ := by
    rw [hWv]; simp only [inner_add_right, real_inner_smul_right]
  have CWe : ⟪C, W⟫ = ⟪C, U⟫ + uf s t A w0 * ⟪C, B⟫ + vf s t A w0 * ⟪C, C⟫ := by
    rw [hWv]; simp only [inner_add_right, real_inner_smul_right]
  have UWe : ⟪U, W⟫ = ⟪U, U⟫ + uf s t A w0 * ⟪U, B⟫ + vf s t A w0 * ⟪U, C⟫ := by
    rw [hWv]; simp only [inner_add_right, real_inner_smul_right]
  have UTe : ⟪U, T⟫ = ⟪U, U⟫ + uf s t R (g * (R - 1)) * ⟪U, B⟫ + vf s t R (g * (R - 1)) * ⟪U, C⟫ := by
    rw [hTv]; simp only [inner_add_right, real_inner_smul_right]
  have BTe : ⟪B, T⟫ = ⟪B, U⟫ + uf s t R (g * (R - 1)) * ⟪B, B⟫ + vf s t R (g * (R - 1)) * ⟪B, C⟫ := by
    rw [hTv]; simp only [inner_add_right, real_inner_smul_right]
  simp only [cUB, cUC, cBC] at BWe CWe BTe
  have BTd : ⟪B, T⟫ = ⟪X, T⟫ - s * ⟪X, T⟫ - t * ⟪Y, T⟫ := by
    simp only [hB, inner_sub_left, inner_add_left, real_inner_smul_left]; try ring
  have UTd : ⟪U, T⟫ = ⟪Z, T⟫ - s * ⟪X, T⟫ - t * ⟪Y, T⟫ := by
    simp only [hU, inner_sub_left, inner_add_left, real_inner_smul_left]; try ring
  have xC : ⟪k • Z - c • X - e • Y, C⟫
      = k * (⟪U, C⟫ + mf s t c k E * ⟪B, C⟫ + nf s t c k E * ⟪C, C⟫) := by
    rw [hxv, hmf, hnf]
    simp only [inner_add_left, real_inner_smul_left]
  -- the scalars
  have hd : 0 < -⟪X, W⟫ := by
    rw [hW5] at hWW
    by_contra hn; push Not at hn
    have := mul_nonpos_of_nonneg_of_nonpos hA0.le hn
    linarith
  refine slide_scalar s t c k g A R w0 ⟪B, B⟫ ⟪C, C⟫ ⟪U, T⟫ ⟪B, T⟫ (-⟪X, W⟫) (-⟪U, B⟫) (-⟪U, C⟫)
    (-⟪B, C⟫) hs ht1 hg0 hk hL hg hAk hAR hw0 hw1 huP hd (by linarith) (by linarith) (by linarith)
    ?_ ?_ ?_ ?_ ?_ ?_ h3
  · rw [hW5] at BW; linarith
  · rw [hW5] at CW; linarith
  · rw [hW5] at UW; linarith
  · linarith
  · linarith
  · have h' : 0 ≤ k * (⟪U, C⟫ + mf s t c k E * ⟪B, C⟫ + nf s t c k E * ⟪C, C⟫) := xC ▸ hrow
    have := nonneg_of_mul_nonneg_right h' hk
    linarith

end link

/-! ### The shape letters and the region -/

noncomputable def gL (c e k : ℝ) : ℝ := e / (1 + c - k)
noncomputable def dl (a b h : ℝ) : ℝ := (b + h - 1) / a
noncomputable def Rr (a b h c e k : ℝ) : ℝ := (1 + gL c e k) / (gL c e k + dl a b h)

/-- The region of A169 (strict facing signs at P, Q, T, C, and inequality (3)). -/
structure RegionSlidePerpL (a b h c e k s t : ℝ) : Prop where
  hs : 1 < s
  hk : k < 1 + c
  hAk : h * (1 + c) < a * k
  hgd : 0 < gL c e k + dl a b h
  hAR : a / h < Rr a b h c e k
  P0 : ffp a b h c e k s t (-(a / h)) (-(gL c e k * (1 + c - k) / k)) 1 0 < 0
  P2 : ffp a b h c e k s t (-(a / h)) (-(gL c e k * (1 + c - k) / k)) 1 2 < 0
  P3 : ffp a b h c e k s t (-(a / h)) (-(gL c e k * (1 + c - k) / k)) 1 3 < 0
  P6 : 0 < ffp a b h c e k s t (-(a / h)) (-(gL c e k * (1 + c - k) / k)) 1 6
  P7 : 0 < ffp a b h c e k s t (-(a / h)) (-(gL c e k * (1 + c - k) / k)) 1 7
  P8 : 0 < ffp a b h c e k s t (-(a / h)) (-(gL c e k * (1 + c - k) / k)) 1 8
  Q0 : ffp a b h c e k s t (-(a / h)) (-(gL c e k * (a / h - 1))) 1 0 < 0
  Q2 : ffp a b h c e k s t (-(a / h)) (-(gL c e k * (a / h - 1))) 1 2 < 0
  Q3 : ffp a b h c e k s t (-(a / h)) (-(gL c e k * (a / h - 1))) 1 3 < 0
  Q4 : ffp a b h c e k s t (-(a / h)) (-(gL c e k * (a / h - 1))) 1 4 < 0
  Q7 : 0 < ffp a b h c e k s t (-(a / h)) (-(gL c e k * (a / h - 1))) 1 7
  Q8 : 0 < ffp a b h c e k s t (-(a / h)) (-(gL c e k * (a / h - 1))) 1 8
  T0 : ffp a b h c e k s t (-(Rr a b h c e k)) (-(gL c e k * (Rr a b h c e k - 1))) 1 0 < 0
  T1 : ffp a b h c e k s t (-(Rr a b h c e k)) (-(gL c e k * (Rr a b h c e k - 1))) 1 1 < 0
  T2 : ffp a b h c e k s t (-(Rr a b h c e k)) (-(gL c e k * (Rr a b h c e k - 1))) 1 2 < 0
  T4 : ffp a b h c e k s t (-(Rr a b h c e k)) (-(gL c e k * (Rr a b h c e k - 1))) 1 4 < 0
  T7 : 0 < ffp a b h c e k s t (-(Rr a b h c e k)) (-(gL c e k * (Rr a b h c e k - 1))) 1 7
  T8 : 0 < ffp a b h c e k s t (-(Rr a b h c e k)) (-(gL c e k * (Rr a b h c e k - 1))) 1 8
  C0 : ffp a b h c e k s t (-s) (1 - t) 0 0 ≤ 0
  C1 : ffp a b h c e k s t (-s) (1 - t) 0 1 < 0
  C2 : ffp a b h c e k s t (-s) (1 - t) 0 2 ≤ 0
  C3 : ffp a b h c e k s t (-s) (1 - t) 0 3 < 0
  C4 : 0 < ffp a b h c e k s t (-s) (1 - t) 0 4
  C6 : 0 < ffp a b h c e k s t (-s) (1 - t) 0 6
  C7 : 0 < ffp a b h c e k s t (-s) (1 - t) 0 7
  h3 : s * uf s t (a / h) (gL c e k * (a / h - 1)) *
      (1 + Fval (nf s t c k (gL c e k * (1 + c - k) / k)) (vf s t (a / h) (gL c e k * (1 + c - k) / k))
        (vf s t (Rr a b h c e k) (gL c e k * (Rr a b h c e k - 1))))
    < (s - 1) * uf s t (Rr a b h c e k) (gL c e k * (Rr a b h c e k - 1))

/-- The view `V(r,w) = (x3-x1) - r (x4-x1) - w (x5-x1)`; `Y N (-r) (-w) 1 = - V`. -/
noncomputable abbrev Vf {x : Fin 7 → ℝ³} (_N : NF29 x) (r w : ℝ) : ℝ³ :=
  (x 3 - x 1) - r • (x 4 - x 1) - w • (x 5 - x 1)

section geom
variable {x : Fin 7 → ℝ³}

lemma YV (N : NF29 x) (r w : ℝ) : Y N (-r) (-w) 1 = -(Vf N r w) := by
  unfold Y Vf; module

lemma ip_V (N : NF29 x) (r w : ℝ) (i j : Fin 7) :
    ⟪x i, Y N (-r) (-w) 1⟫ - ⟪x j, Y N (-r) (-w) 1⟫ = -⟪x i - x j, Vf N r w⟫ := by
  rw [← inner_sub_left, YV, inner_neg_right]

lemma tlY (N : NF29 x) (v1 v2 v3 : ℝ) (i : Fin 9) : tl N (Y N v1 v2 v3) i = N.D ^ 2 * ff N v1 v2 v3 i :=
  inner_Y N v1 v2 v3 i

/-- Rows at P (rim 1235): `z5 >= 0`, `z5 >= z3`. -/
theorem rowsP (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) {a b h c e k s t A E : ℝ}
    (L : Lt N a b h c e k s t)
    (e1 : ffp a b h c e k s t (-A) (-E) 1 1 = 0) (e4 : ffp a b h c e k s t (-A) (-E) 1 4 = 0)
    (f0 : ffp a b h c e k s t (-A) (-E) 1 0 < 0) (f2 : ffp a b h c e k s t (-A) (-E) 1 2 < 0)
    (f3 : ffp a b h c e k s t (-A) (-E) 1 3 < 0) (f6 : 0 < ffp a b h c e k s t (-A) (-E) 1 6)
    (f7 : 0 < ffp a b h c e k s t (-A) (-E) 1 7) (f8 : 0 < ffp a b h c e k s t (-A) (-E) 1 8) :
    0 ≤ ⟪x 5 - x 1, Vf N A E⟫ ∧ ⟪x 3 - x 1, Vf N A E⟫ ≤ ⟪x 5 - x 1, Vf N A E⟫ := by
  have t1 : tl N (x 2 - x 0) 1 < 0 := facet_lt (by decide) (by decide)
  have t4 : 0 < tl N (x 2 - x 0) 4 := facet_gt (by decide) (by decide)
  have := rows1235 N hN ha2 (v1 := -A) (v2 := -E) (v3 := 1) (x 2 - x 0) one_pos
    (Dn_of_p L (Or.inl f0)) (Dn_edge (by rw [ff_eq L]; exact e1) t1) (Dn_of_p L (Or.inl f2))
    (Dn_of_p L (Or.inl f3)) (Up_edge (by rw [ff_eq L]; exact e4) t4) (Up_of_p L (Or.inl f6))
    (Up_of_p L (Or.inl f7)) (Up_of_p L (Or.inl f8))
  obtain ⟨-, -, h51, h53⟩ := this
  have a1 := ip_V N A E 5 1
  have a2 := ip_V N A E 5 3
  constructor
  · linarith
  · have := ip_V N A E 3 1
    rw [inner_sub_left] at a1 a2 this ⊢
    rw [inner_sub_left]; linarith



/-- Row at Q (rim 1435): `z5 <= 0`. -/
theorem rowsQ (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t A J : ℝ}
    (L : Lt N a b h c e k s t) (hh : 0 < h) (hL : 0 < 1 + c - k)
    (e1 : ffp a b h c e k s t (-A) (-J) 1 1 = 0) (e6 : ffp a b h c e k s t (-A) (-J) 1 6 = 0)
    (f0 : ffp a b h c e k s t (-A) (-J) 1 0 < 0) (f2 : ffp a b h c e k s t (-A) (-J) 1 2 < 0)
    (f3 : ffp a b h c e k s t (-A) (-J) 1 3 < 0) (f4 : ffp a b h c e k s t (-A) (-J) 1 4 < 0)
    (f7 : 0 < ffp a b h c e k s t (-A) (-J) 1 7) (f8 : 0 < ffp a b h c e k s t (-A) (-J) 1 8) :
    ⟪x 5 - x 1, Vf N A J⟫ ≤ 0 := by
  have h3 : 0 < vBG3 h c k := by unfold vBG3; exact mul_pos hh (by linarith)
  obtain ⟨t1, t6⟩ := BG_tilt N L h3
  have := rows1435 N hN (v1 := -A) (v2 := -J) (v3 := 1) (wBG N c e k) one_pos
    (Dn_of_p L (Or.inl f0)) (Dn_edge (by rw [ff_eq L]; exact e1) t1) (Dn_of_p L (Or.inl f2))
    (Dn_of_p L (Or.inl f3)) (Dn_of_p L (Or.inl f4)) (Dn_edge (by rw [ff_eq L]; exact e6) t6)
    (Up_of_p L (Or.inl f7)) (Up_of_p L (Or.inl f8))
  obtain ⟨-, h15, -, -⟩ := this
  have a1 := ip_V N A J 5 1
  rw [inner_sub_left]; rw [inner_sub_left] at a1; linarith

/-- Row at T (rim 1435): `z4 <= z3`. -/
theorem rowsT (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t A J : ℝ}
    (L : Lt N a b h c e k s t)
    (e3 : ffp a b h c e k s t (-A) (-J) 1 3 = 0) (e6 : ffp a b h c e k s t (-A) (-J) 1 6 = 0)
    (f0 : ffp a b h c e k s t (-A) (-J) 1 0 < 0) (f1 : ffp a b h c e k s t (-A) (-J) 1 1 < 0)
    (f2 : ffp a b h c e k s t (-A) (-J) 1 2 < 0) (f4 : ffp a b h c e k s t (-A) (-J) 1 4 < 0)
    (f7 : 0 < ffp a b h c e k s t (-A) (-J) 1 7) (f8 : 0 < ffp a b h c e k s t (-A) (-J) 1 8) :
    ⟪x 4 - x 1, Vf N A J⟫ ≤ ⟪x 3 - x 1, Vf N A J⟫ := by
  have t3 : tl N (x 1 - x 3) 3 < 0 := facet_lt (by decide) (by decide)
  have t6 : tl N (x 1 - x 3) 6 < 0 := facet_lt (by decide) (by decide)
  have := rows1435 N hN (v1 := -A) (v2 := -J) (v3 := 1) (x 1 - x 3) one_pos
    (Dn_of_p L (Or.inl f0)) (Dn_of_p L (Or.inl f1)) (Dn_of_p L (Or.inl f2))
    (Dn_edge (by rw [ff_eq L]; exact e3) t3) (Dn_of_p L (Or.inl f4)) (Dn_edge (by rw [ff_eq L]; exact e6) t6)
    (Up_of_p L (Or.inl f7)) (Up_of_p L (Or.inl f8))
  obtain ⟨-, -, h34, -⟩ := this
  have a1 := ip_V N A J 4 1
  have a2 := ip_V N A J 3 1
  rw [inner_sub_left] at a1 a2
  rw [inner_sub_left, inner_sub_left]
  linarith

/-- Row at C (rim 1235, `v3 = 0`, tilted by `Y` at `P`): `z2 >= 0` along `C = x5 - x6`. -/
theorem rowsC (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) {a b h c e k s t A E : ℝ}
    (L : Lt N a b h c e k s t)
    (P0 : ffp a b h c e k s t (-A) (-E) 1 0 < 0) (P2 : ffp a b h c e k s t (-A) (-E) 1 2 < 0)
    (P8 : 0 < ffp a b h c e k s t (-A) (-E) 1 8)
    (C0 : ffp a b h c e k s t (-s) (1 - t) 0 0 ≤ 0) (C1 : ffp a b h c e k s t (-s) (1 - t) 0 1 < 0)
    (C2 : ffp a b h c e k s t (-s) (1 - t) 0 2 ≤ 0) (C3 : ffp a b h c e k s t (-s) (1 - t) 0 3 < 0)
    (C4 : 0 < ffp a b h c e k s t (-s) (1 - t) 0 4) (C6 : 0 < ffp a b h c e k s t (-s) (1 - t) 0 6)
    (C7 : 0 < ffp a b h c e k s t (-s) (1 - t) 0 7) :
    0 ≤ ⟪x 2 - x 1, (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1))⟫ := by
  have hD := stageG_D2pos N
  have hY : Y N (-s) (1 - t) 0 = -((x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1))) := by
    unfold Y; module
  have tl0 : tl N (Y N (-A) (-E) 1) 0 < 0 := by
    rw [tlY, ff_eq L]; exact mul_neg_of_pos_of_neg hD P0
  have tl2 : tl N (Y N (-A) (-E) 1) 2 < 0 := by
    rw [tlY, ff_eq L]; exact mul_neg_of_pos_of_neg hD P2
  have tl8 : 0 < tl N (Y N (-A) (-E) 1) 8 := by
    rw [tlY, ff_eq L]; exact mul_pos hD P8
  have tl5 : 0 < tl N (Y N (-A) (-E) 1) 5 := by
    rw [tlY, ff_eq L, ffp_5]; exact mul_pos hD one_pos
  have e5 : ff N (-s) (1 - t) 0 5 = 0 := by rw [ff_eq L, ffp_5]
  have e8 : ff N (-s) (1 - t) 0 8 = 0 := by rw [ff_eq L, ffp_8]; ring
  have hne : ff N (-s) (1 - t) 0 1 ≠ 0 := by rw [ff_eq L]; exact C1.ne
  have f0 : Dn N (-s) (1 - t) 0 (Y N (-A) (-E) 1) 0 := by
    rcases C0.lt_or_eq with h | h
    · exact Dn_of_p L (Or.inl h)
    · exact Dn_of_p L (Or.inr ⟨h, tl0⟩)
  have f2 : Dn N (-s) (1 - t) 0 (Y N (-A) (-E) 1) 2 := by
    rcases C2.lt_or_eq with h | h
    · exact Dn_of_p L (Or.inl h)
    · exact Dn_of_p L (Or.inr ⟨h, tl2⟩)
  have := rows1235G N hN ha2 (v1 := -s) (v2 := 1 - t) (v3 := 0) (Y N (-A) (-E) 1) le_rfl hne
    (Up_edge e5 tl5) f0 (Dn_of_p L (Or.inl C1)) f2 (Dn_of_p L (Or.inl C3)) (Up_of_p L (Or.inl C4))
    (Up_of_p L (Or.inl C6)) (Up_of_p L (Or.inl C7)) (Up_edge e8 tl8)
  obtain ⟨h21, -, -, -⟩ := this
  rw [← sub_nonpos, ← inner_sub_left, hY, inner_neg_right] at h21
  linarith



lemma ffp_affine (a b h c e k s t A E J w : ℝ) :
    (J - E) * ffp a b h c e k s t (-A) (-w) 1 0 = (J - w) * ffp a b h c e k s t (-A) (-E) 1 0
      + (w - E) * ffp a b h c e k s t (-A) (-J) 1 0 ∧
    (J - E) * ffp a b h c e k s t (-A) (-w) 1 2 = (J - w) * ffp a b h c e k s t (-A) (-E) 1 2
      + (w - E) * ffp a b h c e k s t (-A) (-J) 1 2 ∧
    (J - E) * ffp a b h c e k s t (-A) (-w) 1 3 = (J - w) * ffp a b h c e k s t (-A) (-E) 1 3
      + (w - E) * ffp a b h c e k s t (-A) (-J) 1 3 ∧
    (J - E) * ffp a b h c e k s t (-A) (-w) 1 4 = (J - w) * ffp a b h c e k s t (-A) (-E) 1 4
      + (w - E) * ffp a b h c e k s t (-A) (-J) 1 4 ∧
    (J - E) * ffp a b h c e k s t (-A) (-w) 1 6 = (J - w) * ffp a b h c e k s t (-A) (-E) 1 6
      + (w - E) * ffp a b h c e k s t (-A) (-J) 1 6 ∧
    (J - E) * ffp a b h c e k s t (-A) (-w) 1 7 = (J - w) * ffp a b h c e k s t (-A) (-E) 1 7
      + (w - E) * ffp a b h c e k s t (-A) (-J) 1 7 ∧
    (J - E) * ffp a b h c e k s t (-A) (-w) 1 8 = (J - w) * ffp a b h c e k s t (-A) (-E) 1 8
      + (w - E) * ffp a b h c e k s t (-A) (-J) 1 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8] <;> ring

lemma ip_neg {D f p q α β : ℝ} (hD : 0 < D) (h : D * f = α * p + β * q) (hα : 0 ≤ α) (hβ : 0 < β)
    (hp : p ≤ 0) (hq : q < 0) : f < 0 := by
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg hD.le hn, mul_nonpos_of_nonneg_of_nonpos hα hp, mul_neg_of_pos_of_neg hβ hq]

lemma ip_nn {D f p q α β : ℝ} (hD : 0 < D) (h : D * f = α * p + β * q) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ f := by
  by_contra hn; push Not at hn
  nlinarith [mul_neg_of_pos_of_neg hD hn, mul_nonneg hα hp, mul_nonneg hβ hq]

lemma ip_pos {D f p q α β : ℝ} (hD : 0 < D) (h : D * f = α * p + β * q) (hα : 0 ≤ α) (hβ : 0 < β)
    (hp : 0 ≤ p) (hq : 0 < q) : 0 < f := by
  by_contra hn; push Not at hn
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hD.le hn, mul_nonneg hα hp, mul_pos hβ hq]

lemma WW_of (N : NF29 x) (r w : ℝ) :
    0 < ⟪x 3 - x 1, Vf N r w⟫ - r * ⟪x 4 - x 1, Vf N r w⟫ - w * ⟪x 5 - x 1, Vf N r w⟫ := by
  have h := Y_self N (v1 := -r) (v2 := -w) (v3 := 1) one_pos
  have a4 := ip_V N r w 1 4
  have a5 := ip_V N r w 1 5
  have a3 := ip_V N r w 1 3
  rw [inner_sub_left] at a4 a5 a3
  rw [a4, a5, a3] at h
  rw [inner_sub_left, inner_sub_left, inner_sub_left]
  linarith

/-- The first claim of A169, as an assumption (Part 1). -/
def PerpClaim (N : NF29 x) (a b h c e k s t : ℝ) : Prop :=
  ∀ A w : ℝ, a = A * h → 0 < h → 0 < a → 0 ≤ e → 0 < k → 0 < 1 + c - k → 1 + c < k * A →
    ffp a b h c e k s t (-A) (-w) 1 0 < 0 → ffp a b h c e k s t (-A) (-w) 1 2 < 0 →
    ffp a b h c e k s t (-A) (-w) 1 3 < 0 → ffp a b h c e k s t (-A) (-w) 1 4 < 0 →
    0 ≤ ffp a b h c e k s t (-A) (-w) 1 6 → 0 < ffp a b h c e k s t (-A) (-w) 1 7 →
    0 < ffp a b h c e k s t (-A) (-w) 1 8 →
    ⟪x 5 - x 1, Y N (-A) (-w) 1⟫ = 0 → 0 ≤ ⟪x 3 - x 1, Y N (-A) (-w) 1⟫



theorem perpClaim (N : NF29 x) (hN : IsNopert (univ.image x)) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) :
    PerpClaim N a b h c e k s t :=
  fun _ _ hA hh hap _ hk hL hkA _ f2 f3 f4 f6 _ f8 h5 => perp_z3_nonpos N hN L hA hh hap hk hL hkA f2 f3 f4 f6 f8 h5

set_option maxHeartbeats 1000000 in
/-- The wiring of A169: rows at P, Q, T, C, the perpendicular `W`, the metric link. -/
theorem region_core (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hOB : OB6 x)
    {a b h c e k s t A g R E JA JR : ℝ} (L : Lt N a b h c e k s t)
    (hperp : PerpClaim N a b h c e k s t)
    (hE : E = g * (1 + c - k) / k) (hJA : JA = g * (A - 1)) (hJR : JR = g * (R - 1))
    (hA : a = A * h) (heg : e = g * (1 + c - k)) (hs : 1 < s) (hkc : k < 1 + c)
    (hAk : 1 + c < k * A) (hAR : A < R) (ht1 : t < 1)
    (R3 : ffp a b h c e k s t (-R) (-JR) 1 3 = 0)
    (P0 : ffp a b h c e k s t (-A) (-E) 1 0 < 0) (P2 : ffp a b h c e k s t (-A) (-E) 1 2 < 0)
    (P3 : ffp a b h c e k s t (-A) (-E) 1 3 < 0) (P6 : 0 < ffp a b h c e k s t (-A) (-E) 1 6)
    (P7 : 0 < ffp a b h c e k s t (-A) (-E) 1 7) (P8 : 0 < ffp a b h c e k s t (-A) (-E) 1 8)
    (Q0 : ffp a b h c e k s t (-A) (-JA) 1 0 < 0) (Q2 : ffp a b h c e k s t (-A) (-JA) 1 2 < 0)
    (Q3 : ffp a b h c e k s t (-A) (-JA) 1 3 < 0) (Q4 : ffp a b h c e k s t (-A) (-JA) 1 4 < 0)
    (Q7 : 0 < ffp a b h c e k s t (-A) (-JA) 1 7) (Q8 : 0 < ffp a b h c e k s t (-A) (-JA) 1 8)
    (T0 : ffp a b h c e k s t (-R) (-JR) 1 0 < 0) (T1 : ffp a b h c e k s t (-R) (-JR) 1 1 < 0)
    (T2 : ffp a b h c e k s t (-R) (-JR) 1 2 < 0) (T4 : ffp a b h c e k s t (-R) (-JR) 1 4 < 0)
    (T7 : 0 < ffp a b h c e k s t (-R) (-JR) 1 7) (T8 : 0 < ffp a b h c e k s t (-R) (-JR) 1 8)
    (C0 : ffp a b h c e k s t (-s) (1 - t) 0 0 ≤ 0) (C1 : ffp a b h c e k s t (-s) (1 - t) 0 1 < 0)
    (C2 : ffp a b h c e k s t (-s) (1 - t) 0 2 ≤ 0) (C3 : ffp a b h c e k s t (-s) (1 - t) 0 3 < 0)
    (C4 : 0 < ffp a b h c e k s t (-s) (1 - t) 0 4) (C6 : 0 < ffp a b h c e k s t (-s) (1 - t) 0 6)
    (C7 : 0 < ffp a b h c e k s t (-s) (1 - t) 0 7)
    (h3 : s * uf s t A (g * (A - 1)) * (1 + Fval (nf s t c k (g * (1 + c - k) / k))
        (vf s t A (g * (1 + c - k) / k)) (vf s t R (g * (R - 1))))
      < (s - 1) * uf s t R (g * (R - 1))) : False := by
  have hh : 0 < h := by rw [L.hh]; exact N.hh0
  have hkpos : 0 < k := by rw [L.hk]; exact N.hh2
  have hepos : 0 < e := by rw [L.he]; linarith [N.hb2]
  have hcpos : 0 < c := by rw [L.hc]; linarith
  have hapos : 0 < a := by rw [L.ha]; linarith [N.ha0]
  have htpos : 0 < t := by rw [L.ht]; exact N.ht
  have hLp : 0 < 1 + c - k := by linarith
  have hg0 : 0 < g := by
    by_contra hn; push Not at hn; nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hLp.le]
  have hA1 : 1 < A := by nlinarith
  have hS : 0 < s + t - 1 := by linarith
  have hEk : E * k = e := by rw [hE, heg]; field_simp
  have e1P : ffp a b h c e k s t (-A) (-E) 1 1 = 0 := by rw [ffp_1]; linarith
  have e4P : ffp a b h c e k s t (-A) (-E) 1 4 = 0 := by rw [ffp_4]; linarith
  have e1Q : ffp a b h c e k s t (-A) (-JA) 1 1 = 0 := by rw [ffp_1]; linarith
  have e6Q : ffp a b h c e k s t (-A) (-JA) 1 6 = 0 := by rw [ffp_6, hJA, heg]; ring
  have e6T : ffp a b h c e k s t (-R) (-JR) 1 6 = 0 := by rw [ffp_6, hJR, heg]; ring
  obtain ⟨hP5, hP53⟩ := rowsP N hN ha2 L e1P e4P P0 P2 P3 P6 P7 P8
  have hQ5 := rowsQ N hN L hh hLp e1Q e6Q Q0 Q2 Q3 Q4 Q7 Q8
  have hT := rowsT N hN L R3 e6T T0 T1 T2 T4 T7 T8
  have hC := rowsC N hN ha2 L P0 P2 P8 C0 C1 C2 C3 C4 C6 C7
  have hY0 : x 5 - x 1 ≠ 0 := sub_ne_zero.2 (fun h => absurd (N.inj h) (by decide))
  have hYY : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ := real_inner_self_pos.2 hY0
  obtain ⟨w0, hw0def⟩ : ∃ w0 : ℝ, ⟪x 5 - x 1, x 5 - x 1⟫ * w0
      = ⟪x 5 - x 1, (x 3 - x 1) - A • (x 4 - x 1)⟫ :=
    ⟨⟪x 5 - x 1, (x 3 - x 1) - A • (x 4 - x 1)⟫ / ⟪x 5 - x 1, x 5 - x 1⟫, by field_simp⟩
  have z5 : ∀ w : ℝ, ⟪x 5 - x 1, Vf N A w⟫ = ⟪x 5 - x 1, x 5 - x 1⟫ * (w0 - w) := by
    intro w
    have : ⟪x 5 - x 1, Vf N A w⟫
        = ⟪x 5 - x 1, (x 3 - x 1) - A • (x 4 - x 1)⟫ - w * ⟪x 5 - x 1, x 5 - x 1⟫ := by
      show ⟪x 5 - x 1, ((x 3 - x 1) - A • (x 4 - x 1)) - w • (x 5 - x 1)⟫ = _
      rw [inner_sub_right, real_inner_smul_right]
    rw [this]; linarith [hw0def]
  have hwE : E ≤ w0 := by
    by_contra hn; push Not at hn
    have := mul_pos hYY (sub_pos.2 hn)
    linarith [z5 E]
  have hwJ : w0 ≤ JA := by
    by_contra hn; push Not at hn
    have := mul_pos hYY (sub_pos.2 hn)
    linarith [z5 JA]
  have hW5 : ⟪x 5 - x 1, Vf N A w0⟫ = 0 := by rw [z5]; ring
  have hW3 : ⟪x 3 - x 1, Vf N A w0⟫ ≤ 0 := by
    rcases hwE.eq_or_lt with h' | h'
    · subst h'
      linarith
    · have hD : 0 < JA - E := by linarith
      have hα : 0 ≤ JA - w0 := by linarith
      have hβ : 0 < w0 - E := by linarith
      obtain ⟨i0, i2, i3, i4, i6, i7, i8⟩ := ffp_affine a b h c e k s t A E JA w0
      have f0 : ffp a b h c e k s t (-A) (-w0) 1 0 < 0 := ip_neg hD i0 hα hβ P0.le Q0
      have f2 : ffp a b h c e k s t (-A) (-w0) 1 2 < 0 := ip_neg hD i2 hα hβ P2.le Q2
      have f3 : ffp a b h c e k s t (-A) (-w0) 1 3 < 0 := ip_neg hD i3 hα hβ P3.le Q3
      have f4 : ffp a b h c e k s t (-A) (-w0) 1 4 < 0 := ip_neg hD i4 hα hβ e4P.le Q4
      have f6 : 0 ≤ ffp a b h c e k s t (-A) (-w0) 1 6 := ip_nn hD i6 hα hβ.le P6.le e6Q.ge
      have f7 : 0 < ffp a b h c e k s t (-A) (-w0) 1 7 := ip_pos hD i7 hα hβ P7.le Q7
      have f8 : 0 < ffp a b h c e k s t (-A) (-w0) 1 8 := ip_pos hD i8 hα hβ P8.le Q8
      have h5 : ⟪x 5 - x 1, Y N (-A) (-w0) 1⟫ = 0 := by
        rw [YV, inner_neg_right, hW5]; simp
      have := hperp A w0 hA hh hapos hepos.le hkpos hLp hAk f0 f2 f3 f4 f6 f7 f8 h5
      rw [YV, inner_neg_right] at this; linarith
  have hg : g * (s - 1) < t := by
    have := T7
    rw [ffp_7, hJR] at this
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ R - 1) (sub_nonneg.2 hn)]
  have huP : 0 < uf s t A (g * (1 + c - k) / k) := by
    have : uf s t A (g * (1 + c - k) / k) = ffp a b h c e k s t (-A) (-E) 1 8 / (s + t - 1) := by
      rw [ffp_8, ← hE]; unfold uf; congr 1; ring
    rw [this]; exact div_pos P8 hS
  have hx2 : x 2 - x 1 = k • (x 3 - x 1) - c • (x 4 - x 1) - e • (x 5 - x 1) := by
    rw [L.hk, L.hc, L.he]; nf29_vec N
  have h36 : x 3 - x 6 = (x 3 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by
    rw [L.hs, L.ht]; nf29_vec N
  have h46 : x 4 - x 6 = (x 4 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by
    rw [L.hs, L.ht]; nf29_vec N
  have h56 : x 5 - x 6 = (x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1)) := by
    rw [L.hs, L.ht]; nf29_vec N
  obtain ⟨o1, o2, o3⟩ := hOB
  rw [h36, h46] at o1; rw [h36, h56] at o2; rw [h46, h56] at o3
  rw [hx2] at hC
  subst hE hJA hJR
  exact slide_link (x 4 - x 1) (x 5 - x 1) (x 3 - x 1) s t c k e g A R w0 hs ht1 hg0 hkpos hkc hcpos
    heg hg hAk hAR hwE hwJ huP o1 o2 o3 hW5 hW3 (WW_of N A w0) hT hC h3



/-- `RegionSlidePerpL` plus the perpendicular claim gives `False` on a Nopert normal form. -/
theorem region_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hOB : OB6 x)
    {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (ht1 : t < 1)
    (R : RegionSlidePerpL a b h c e k s t) : False := by
  have hh : 0 < h := by rw [L.hh]; exact N.hh0
  have hkpos : 0 < k := by rw [L.hk]; exact N.hh2
  have hapos : 0 < a := by rw [L.ha]; linarith [N.ha0]
  have hLp : 0 < 1 + c - k := by linarith [R.hk]
  have hRe : Rr a b h c e k * (gL c e k + dl a b h) = 1 + gL c e k := by
    unfold Rr; exact div_mul_cancel₀ _ R.hgd.ne'
  have hdl : dl a b h * a = b + h - 1 := by unfold dl; field_simp
  refine region_core N hN ha2 hOB L (perpClaim N hN L) rfl rfl rfl (by field_simp) ?_ R.hs R.hk ?_ R.hAR ht1 ?_
    R.P0 R.P2 R.P3 R.P6 R.P7 R.P8 R.Q0 R.Q2 R.Q3 R.Q4 R.Q7 R.Q8 R.T0 R.T1 R.T2 R.T4 R.T7 R.T8
    R.C0 R.C1 R.C2 R.C3 R.C4 R.C6 R.C7 R.h3
  · unfold gL; field_simp
  · have := R.hAk
    rw [show k * (a / h) = a * k / h by ring, lt_div_iff₀ hh]; linarith
  · rw [ffp_3]; linear_combination a * hRe - Rr a b h c e k * hdl

end geom

/-! ### Wiring -/

/-- The region as a condition on a normal form. -/
def RegionSlidePerp {x : Fin 7 → ℝ³} (N : NF29 x) : Prop :=
  RegionSlidePerpL (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

/-- `StageGOpen29L` with the extra hypothesis that the shape is outside the region. -/
def StageGOpen29M : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → False

theorem not_regionSlidePerp_of {x : Fin 7 → ℝ³} {N : NF29 x} (hN : IsNopert (univ.image x))
    (hD : StageGDomain N) (ht : N.t < 1) : ¬ RegionSlidePerp N := fun hR =>
  region_false N hN hD.ha2 hD.hOB (a := -N.a0) (b := N.b0) (h := N.h0) (c := -N.a2)
    (e := -N.b2) (k := N.h2) (s := N.s) (t := N.t) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ht hR

theorem stageGOpen29L_of_M (hM : StageGOpen29M) : StageGOpen29L := by
  intro x N hN hS hA hW hC hT ht ha
  exact hM hN hS hA hW hC hT ht ha (not_regionSlidePerp_of hN hS.1.1.stageGDomain ht)

/-- Satisfiability: the region holds at `(a,b,h,c,e,k,s,t) = (3,2/5,1/2,3,1/2,1,3,1/2)`. -/
example : RegionSlidePerpL 3 (2/5) (1/2) 3 (1/2) 1 3 (1/2) := by
  constructor <;>
    norm_num [gL, dl, Rr, ffp_0, ffp_1, ffp_2, ffp_3, ffp_4, ffp_5, ffp_6, ffp_7, ffp_8, uf, vf, nf, Fval]

end Minimality.H29.SlidePerp
