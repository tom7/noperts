module

public import Minimality.ChainTails16

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# EdgeOrient24: edge orientation table of type 24

For every edge `(i, j)` (`i < j`) of the type-24 polytope, lying on the facets `a < b`:
`orientSign x * det3 (x j - x i) (F.N a) (F.N b)` has a fixed sign, from `S0xFac 9 s0x_S24 x` alone.
Method: `det3_edge_normals_iff` reduces to the vertex tetrahedron `tet x i j p q`; sign propagates from
the frame tetrahedron `(1; 0, 2, 6)` by `tet_step` (same side of a facet plane, same sign).
-/

namespace Minimality.EdgeOrient24

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.CircleViews2 Minimality.ChainTails14 Minimality.ChainTails15
  Minimality.ChainTails16

/-- Vertex tetrahedron determinant. -/
noncomputable def tet (x : Fin 7 → ℝ³) (a b c d : Fin 7) : ℝ :=
  Minimality.det3 (x b - x a) (x c - x a) (x d - x a)

/-- The frame determinant. -/
noncomputable def frameDet24 (x : Fin 7 → ℝ³) : ℝ := (frameE x 1 0 2 6).det

macro "tet_perm" : tactic => `(tactic| (simp only [tet, Minimality.det3_expand, PiLp.sub_apply]; ring))
macro "tet_base" : tactic => `(tactic|
  (simp only [tet, frameDet24, Minimality.det3_expand, frameE, Matrix.det_fin_three, PiLp.sub_apply]
   dsimp [Matrix.of_apply]; ring))

private theorem det3_perm23' (e u v : ℝ³) :
    Minimality.det3 e v u = -Minimality.det3 e u v := by
  simp only [Minimality.det3_expand]; ring

private theorem det3_neg1 (e u v : ℝ³) :
    Minimality.det3 (-e) u v = -Minimality.det3 e u v := by
  simp only [Minimality.det3_expand]
  simp only [PiLp.neg_apply]; ring

/-- Same side of a facet plane, same sign: for `i, j, p` on facet `a` and `y, y'` off it,
`tet i j p y` and `tet i j p y'` have the same strict sign (given one nonzero). -/
public theorem tet_step {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {a : Fin 9}
    {i j p y y' : Fin 7}
    (hi : i ∈ s0x_S24 a) (hj : j ∈ s0x_S24 a) (hp : p ∈ s0x_S24 a)
    (hy : y ∉ s0x_S24 a) (hy' : y' ∉ s0x_S24 a) {w : ℝ}
    (h : 0 < tet x i j p y * w) : 0 < tet x i j p y' * w := by
  set e := x j - x i
  set u := x p - x i
  have hae : ⟪F.N a, e⟫ = 0 := by rw [F.inner_sub, F.zero a j hj, F.zero a i hi, sub_self]
  have hau : ⟪F.N a, u⟫ = 0 := by rw [F.inner_sub, F.zero a p hp, F.zero a i hi, sub_self]
  have hT : tet x i j p y ≠ 0 := by intro h0; rw [h0, zero_mul] at h; exact lt_irrefl _ h
  have hcr : Minimality.cross e u ≠ 0 := by
    intro h0
    apply hT
    show Minimality.det3 e u (x y - x i) = 0
    rw [Minimality.det3, h0, inner_zero_left]
  obtain ⟨l, hl⟩ := exists_smul_cross hcr hae hau
  have hf : ∀ z, F.f a (x z) = l * tet x i j p z := by
    intro z
    have h1 : tet x i j p z = ⟪Minimality.cross e u, x z - x i⟫ := rfl
    rw [h1, ← real_inner_smul_left, ← hl, F.inner_sub, F.zero a i hi, sub_zero]
  have h1 := F.neg a y hy
  have h2 := F.neg a y' hy'
  rw [hf] at h1 h2
  by_contra hc
  replace hc := not_lt.mp hc
  have h3 : (tet x i j p y' * w) * (l * tet x i j p y) = (tet x i j p y * w) * (l * tet x i j p y') := by
    ring
  have h4 : (tet x i j p y * w) * (l * tet x i j p y') < 0 := mul_neg_of_pos_of_neg h h2
  have h5 : 0 ≤ (tet x i j p y' * w) * (l * tet x i j p y) :=
    mul_nonneg_of_nonpos_of_nonpos hc h1.le
  linarith

/-- Both sign implications for an edge, from one nonzero tetrahedron. -/
private theorem edge_signs {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {i j p q : Fin 7} {a b : Fin 9}
    (hia : i ∈ s0x_S24 a) (hja : j ∈ s0x_S24 a) (hpa : p ∈ s0x_S24 a)
    (hib : i ∈ s0x_S24 b) (hjb : j ∈ s0x_S24 b) (hqb : q ∈ s0x_S24 b)
    (hpb : p ∉ s0x_S24 b) (hqa : q ∉ s0x_S24 a) (hT : tet x i j p q ≠ 0) :
    (0 < tet x i j p q → Minimality.det3 (x j - x i) (F.N a) (F.N b) < 0) ∧
    (tet x i j p q < 0 → 0 < Minimality.det3 (x j - x i) (F.N a) (F.N b)) := by
  have he : x j - x i ≠ 0 := by
    intro h0; apply hT; show Minimality.det3 (x j - x i) _ _ = 0
    rw [h0]; simp only [Minimality.det3_expand]; simp
  have hiff := det3_edge_normals_iff F hia hja hpa hib hjb hqb hpb hqa he
  have hiff2 := det3_edge_normals_iff F (p := q) (q := p) (a := b) (b := a)
    hib hjb hqb hia hja hpa hqa hpb he
  rw [det3_perm23' (x j - x i) (F.N a) (F.N b)] at hiff2
  have ht : Minimality.det3 (x j - x i) (x q - x i) (x p - x i) = -tet x i j p q := by
    show Minimality.det3 (x j - x i) (x q - x i) (x p - x i) = -Minimality.det3 _ _ _
    exact det3_perm23' _ _ _
  rw [ht] at hiff2
  constructor
  · intro h; exact hiff.2 h
  · intro h
    have := hiff2.2 (neg_pos.mpr h)
    linarith

private theorem edgeP {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {i j p q : Fin 7} {a b : Fin 9}
    (hia : i ∈ s0x_S24 a) (hja : j ∈ s0x_S24 a) (hpa : p ∈ s0x_S24 a)
    (hib : i ∈ s0x_S24 b) (hjb : j ∈ s0x_S24 b) (hqb : q ∈ s0x_S24 b)
    (hpb : p ∉ s0x_S24 b) (hqa : q ∉ s0x_S24 a)
    (h : 0 < tet x i j p q * ((1:ℝ) * frameDet24 x)) :
    orientSign x * Minimality.det3 (x j - x i) (F.N a) (F.N b) < 0 := by
  have hT : tet x i j p q ≠ 0 := by intro h0; rw [h0, zero_mul] at h; exact lt_irrefl _ h
  obtain ⟨hA, hB⟩ := edge_signs F hia hja hpa hib hjb hqb hpb hqa hT
  have hE : frameDet24 x ≠ 0 := frameE_det_ne_of_fac F
  unfold orientSign
  change 0 < tet x i j p q * ((1:ℝ) * (frameE x 1 0 2 6).det) at h
  rcases lt_or_gt_of_ne hE with hlt | hgt
  · have hlt' : (frameE x 1 0 2 6).det < 0 := hlt
    simp only [not_lt.mpr hlt'.le, ↓reduceIte]
    have : tet x i j p q < 0 := by nlinarith
    have := hB this
    linarith
  · have hgt' : 0 < (frameE x 1 0 2 6).det := hgt
    simp only [hgt', ↓reduceIte]
    have : 0 < tet x i j p q := by nlinarith
    have := hA this
    linarith

private theorem edgeN {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {i j p q : Fin 7} {a b : Fin 9}
    (hia : i ∈ s0x_S24 a) (hja : j ∈ s0x_S24 a) (hpa : p ∈ s0x_S24 a)
    (hib : i ∈ s0x_S24 b) (hjb : j ∈ s0x_S24 b) (hqb : q ∈ s0x_S24 b)
    (hpb : p ∉ s0x_S24 b) (hqa : q ∉ s0x_S24 a)
    (h : 0 < tet x i j p q * ((-1:ℝ) * frameDet24 x)) :
    0 < orientSign x * Minimality.det3 (x j - x i) (F.N a) (F.N b) := by
  have hT : tet x i j p q ≠ 0 := by intro h0; rw [h0, zero_mul] at h; exact lt_irrefl _ h
  obtain ⟨hA, hB⟩ := edge_signs F hia hja hpa hib hjb hqb hpb hqa hT
  have hE : frameDet24 x ≠ 0 := frameE_det_ne_of_fac F
  unfold orientSign
  change 0 < tet x i j p q * ((-1:ℝ) * (frameE x 1 0 2 6).det) at h
  rcases lt_or_gt_of_ne hE with hlt | hgt
  · have hlt' : (frameE x 1 0 2 6).det < 0 := hlt
    simp only [not_lt.mpr hlt'.le, ↓reduceIte]
    have : 0 < tet x i j p q := by nlinarith
    have := hA this
    linarith
  · have hgt' : 0 < (frameE x 1 0 2 6).det := hgt
    simp only [hgt', ↓reduceIte]
    have : tet x i j p q < 0 := by nlinarith
    have := hB this
    linarith

private theorem tetS0126 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 1 2 6 * ((-1:ℝ) * frameDet24 x) := by
  have e : tet x 0 1 2 6 = -frameDet24 x := by tet_base
  have hd : frameDet24 x ≠ 0 := frameE_det_ne_of_fac F
  rw [e]; nlinarith [sq_pos_of_ne_zero hd]

private theorem tetS0123 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 1 2 3 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS0126 F
  have e1 : tet x 0 1 2 6 = (1:ℝ) * tet x 0 1 2 6 := by tet_perm
  have h1 : 0 < tet x 0 1 2 6 * ((1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 0) (y' := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 1 2 3 = (1:ℝ) * tet x 0 1 2 3 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS0124 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 1 2 4 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS0126 F
  have e1 : tet x 0 1 2 6 = (1:ℝ) * tet x 0 1 2 6 := by tet_perm
  have h1 : 0 < tet x 0 1 2 6 * ((1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 0) (y' := 4) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 1 2 4 = (1:ℝ) * tet x 0 1 2 4 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS0125 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 1 2 5 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS0126 F
  have e1 : tet x 0 1 2 6 = (1:ℝ) * tet x 0 1 2 6 := by tet_perm
  have h1 : 0 < tet x 0 1 2 6 * ((1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 0) (y' := 5) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 1 2 5 = (1:ℝ) * tet x 0 1 2 5 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS0146 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 1 4 6 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS0126 F
  have e1 : tet x 0 1 2 6 = (-1:ℝ) * tet x 0 1 6 2 := by tet_perm
  have h1 : 0 < tet x 0 1 6 2 * ((-1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 1) (y' := 4) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 1 4 6 = (-1:ℝ) * tet x 0 1 6 4 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS0346 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 3 4 6 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS0146 F
  have e1 : tet x 0 1 4 6 = (1:ℝ) * tet x 0 4 6 1 := by tet_perm
  have h1 : 0 < tet x 0 4 6 1 * ((1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 4) (y' := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 3 4 6 = (1:ℝ) * tet x 0 4 6 3 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS0134 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 1 3 4 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS0346 F
  have e1 : tet x 0 3 4 6 = (1:ℝ) * tet x 0 3 4 6 := by tet_perm
  have h1 : 0 < tet x 0 3 4 6 * ((1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 3) (y' := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 1 3 4 = (1:ℝ) * tet x 0 3 4 1 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS0235 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 2 3 5 * ((1:ℝ) * frameDet24 x) := by
  have H := tetS0125 F
  have e1 : tet x 0 1 2 5 = (1:ℝ) * tet x 0 2 5 1 := by tet_perm
  have h1 : 0 < tet x 0 2 5 1 * ((1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 2) (y' := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 2 3 5 = (-1:ℝ) * tet x 0 2 5 3 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS0135 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 1 3 5 * ((1:ℝ) * frameDet24 x) := by
  have H := tetS0235 F
  have e1 : tet x 0 2 3 5 = (1:ℝ) * tet x 0 3 5 2 := by tet_perm
  have h1 : 0 < tet x 0 3 5 2 * ((1:ℝ) * ((1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 3) (y' := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 1 3 5 = (1:ℝ) * tet x 0 3 5 1 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS0136 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 1 3 6 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS0126 F
  have e1 : tet x 0 1 2 6 = (-1:ℝ) * tet x 0 1 6 2 := by tet_perm
  have h1 : 0 < tet x 0 1 6 2 * ((-1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 1) (y' := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 1 3 6 = (-1:ℝ) * tet x 0 1 6 3 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS0245 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 2 4 5 * ((1:ℝ) * frameDet24 x) := by
  have H := tetS0125 F
  have e1 : tet x 0 1 2 5 = (1:ℝ) * tet x 0 2 5 1 := by tet_perm
  have h1 : 0 < tet x 0 2 5 1 * ((1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 2) (y' := 4) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 2 4 5 = (-1:ℝ) * tet x 0 2 5 4 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS0145 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 1 4 5 * ((1:ℝ) * frameDet24 x) := by
  have H := tetS0245 F
  have e1 : tet x 0 2 4 5 = (1:ℝ) * tet x 0 4 5 2 := by tet_perm
  have h1 : 0 < tet x 0 4 5 2 * ((1:ℝ) * ((1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 3) (y' := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 1 4 5 = (1:ℝ) * tet x 0 4 5 1 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS0156 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 1 5 6 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS0126 F
  have e1 : tet x 0 1 2 6 = (-1:ℝ) * tet x 0 1 6 2 := by tet_perm
  have h1 : 0 < tet x 0 1 6 2 * ((-1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 1) (y' := 5) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 1 5 6 = (-1:ℝ) * tet x 0 1 6 5 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS0234 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 2 3 4 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS0346 F
  have e1 : tet x 0 3 4 6 = (1:ℝ) * tet x 0 3 4 6 := by tet_perm
  have h1 : 0 < tet x 0 3 4 6 * ((1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 3) (y' := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 2 3 4 = (1:ℝ) * tet x 0 3 4 2 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS1236 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 1 2 3 6 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS0126 F
  have e1 : tet x 0 1 2 6 = (-1:ℝ) * tet x 1 2 6 0 := by tet_perm
  have h1 : 0 < tet x 1 2 6 0 * ((-1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 5) (y' := 3) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 1 2 3 6 = (-1:ℝ) * tet x 1 2 6 3 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS0236 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 2 3 6 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS1236 F
  have e1 : tet x 1 2 3 6 = (-1:ℝ) * tet x 2 3 6 1 := by tet_perm
  have h1 : 0 < tet x 2 3 6 1 * ((-1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 7) (y' := 0) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 2 3 6 = (-1:ℝ) * tet x 2 3 6 0 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS0246 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 2 4 6 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS0146 F
  have e1 : tet x 0 1 4 6 = (1:ℝ) * tet x 0 4 6 1 := by tet_perm
  have h1 : 0 < tet x 0 4 6 1 * ((1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 4) (y' := 2) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 2 4 6 = (1:ℝ) * tet x 0 4 6 2 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS0256 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 2 5 6 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS0125 F
  have e1 : tet x 0 1 2 5 = (1:ℝ) * tet x 0 2 5 1 := by tet_perm
  have h1 : 0 < tet x 0 2 5 1 * ((1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 2) (y' := 6) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 2 5 6 = (1:ℝ) * tet x 0 2 5 6 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS0356 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 3 5 6 * ((1:ℝ) * frameDet24 x) := by
  have H := tetS0235 F
  have e1 : tet x 0 2 3 5 = (1:ℝ) * tet x 0 3 5 2 := by tet_perm
  have h1 : 0 < tet x 0 3 5 2 * ((1:ℝ) * ((1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 3) (y' := 6) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 3 5 6 = (1:ℝ) * tet x 0 3 5 6 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS0456 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 0 4 5 6 * ((1:ℝ) * frameDet24 x) := by
  have H := tetS0146 F
  have e1 : tet x 0 1 4 6 = (1:ℝ) * tet x 0 4 6 1 := by tet_perm
  have h1 : 0 < tet x 0 4 6 1 * ((1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 4) (y' := 5) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 0 4 5 6 = (-1:ℝ) * tet x 0 4 6 5 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS1235 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 1 2 3 5 * ((1:ℝ) * frameDet24 x) := by
  have H := tetS0235 F
  have e1 : tet x 0 2 3 5 = (-1:ℝ) * tet x 2 3 5 0 := by tet_perm
  have h1 : 0 < tet x 2 3 5 0 * ((-1:ℝ) * ((1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 6) (y' := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 1 2 3 5 = (-1:ℝ) * tet x 2 3 5 1 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS1246 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 1 2 4 6 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS0126 F
  have e1 : tet x 0 1 2 6 = (-1:ℝ) * tet x 1 2 6 0 := by tet_perm
  have h1 : 0 < tet x 1 2 6 0 * ((-1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 5) (y' := 4) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 1 2 4 6 = (-1:ℝ) * tet x 1 2 6 4 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS1256 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 1 2 5 6 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS0126 F
  have e1 : tet x 0 1 2 6 = (-1:ℝ) * tet x 1 2 6 0 := by tet_perm
  have h1 : 0 < tet x 1 2 6 0 * ((-1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 5) (y' := 5) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 1 2 5 6 = (-1:ℝ) * tet x 1 2 6 5 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS2345 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 2 3 4 5 * ((1:ℝ) * frameDet24 x) := by
  have H := tetS0235 F
  have e1 : tet x 0 2 3 5 = (-1:ℝ) * tet x 2 3 5 0 := by tet_perm
  have h1 : 0 < tet x 2 3 5 0 * ((-1:ℝ) * ((1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 6) (y' := 4) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 2 3 4 5 = (-1:ℝ) * tet x 2 3 5 4 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS1345 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 1 3 4 5 * ((1:ℝ) * frameDet24 x) := by
  have H := tetS2345 F
  have e1 : tet x 2 3 4 5 = (-1:ℝ) * tet x 3 4 5 2 := by tet_perm
  have h1 : 0 < tet x 3 4 5 2 * ((-1:ℝ) * ((1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 3) (y' := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 1 3 4 5 = (-1:ℝ) * tet x 3 4 5 1 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS1346 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 1 3 4 6 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS0346 F
  have e1 : tet x 0 3 4 6 = (-1:ℝ) * tet x 3 4 6 0 := by tet_perm
  have h1 : 0 < tet x 3 4 6 0 * ((-1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 8) (y' := 1) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 1 3 4 6 = (-1:ℝ) * tet x 3 4 6 1 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS2346 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 2 3 4 6 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS1236 F
  have e1 : tet x 1 2 3 6 = (-1:ℝ) * tet x 2 3 6 1 := by tet_perm
  have h1 : 0 < tet x 2 3 6 1 * ((-1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 7) (y' := 4) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 2 3 4 6 = (-1:ℝ) * tet x 2 3 6 4 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS2356 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 2 3 5 6 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS1236 F
  have e1 : tet x 1 2 3 6 = (-1:ℝ) * tet x 2 3 6 1 := by tet_perm
  have h1 : 0 < tet x 2 3 6 1 * ((-1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 7) (y' := 5) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 2 3 5 6 = (-1:ℝ) * tet x 2 3 6 5 := by tet_perm
  rw [e2]; nlinarith [h2]

private theorem tetS3456 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < tet x 3 4 5 6 * ((-1:ℝ) * frameDet24 x) := by
  have H := tetS0346 F
  have e1 : tet x 0 3 4 6 = (-1:ℝ) * tet x 3 4 6 0 := by tet_perm
  have h1 : 0 < tet x 3 4 6 0 * ((-1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 := tet_step F (a := 8) (y' := 5) (by decide) (by decide) (by decide) (by decide) (by decide) h1
  have e2 : tet x 3 4 5 6 = (-1:ℝ) * tet x 3 4 6 5 := by tet_perm
  rw [e2]; nlinarith [h2]

public theorem edge01_01 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < orientSign x * Minimality.det3 (x 1 - x 0) (F.N 0) (F.N 1) := by
  have H := tetS0126 F
  have e1 : tet x 0 1 2 6 = (1:ℝ) * tet x 0 1 2 6 := by tet_perm
  have h1 : 0 < tet x 0 1 2 6 * ((1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 : 0 < tet x 0 1 2 6 * ((-1:ℝ) * frameDet24 x) := by nlinarith [h1]
  exact edgeN F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2

public theorem edge02_02 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    orientSign x * Minimality.det3 (x 2 - x 0) (F.N 0) (F.N 2) < 0 := by
  have H := tetS0125 F
  have e1 : tet x 0 1 2 5 = (-1:ℝ) * tet x 0 2 1 5 := by tet_perm
  have h1 : 0 < tet x 0 2 1 5 * ((-1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 : 0 < tet x 0 2 1 5 * ((1:ℝ) * frameDet24 x) := by nlinarith [h1]
  exact edgeP F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2

public theorem edge04_34 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    orientSign x * Minimality.det3 (x 4 - x 0) (F.N 3) (F.N 4) < 0 := by
  have H := tetS0346 F
  have e1 : tet x 0 3 4 6 = (-1:ℝ) * tet x 0 4 3 6 := by tet_perm
  have h1 : 0 < tet x 0 4 3 6 * ((-1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 : 0 < tet x 0 4 3 6 * ((1:ℝ) * frameDet24 x) := by nlinarith [h1]
  exact edgeP F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2

public theorem edge05_23 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    orientSign x * Minimality.det3 (x 5 - x 0) (F.N 2) (F.N 3) < 0 := by
  have H := tetS0235 F
  have e1 : tet x 0 2 3 5 = (1:ℝ) * tet x 0 5 2 3 := by tet_perm
  have h1 : 0 < tet x 0 5 2 3 * ((1:ℝ) * ((1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 : 0 < tet x 0 5 2 3 * ((1:ℝ) * frameDet24 x) := by nlinarith [h1]
  exact edgeP F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2

public theorem edge06_14 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < orientSign x * Minimality.det3 (x 6 - x 0) (F.N 1) (F.N 4) := by
  have H := tetS0146 F
  have e1 : tet x 0 1 4 6 = (1:ℝ) * tet x 0 6 1 4 := by tet_perm
  have h1 : 0 < tet x 0 6 1 4 * ((1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 : 0 < tet x 0 6 1 4 * ((-1:ℝ) * frameDet24 x) := by nlinarith [h1]
  exact edgeN F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2

public theorem edge12_05 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < orientSign x * Minimality.det3 (x 2 - x 1) (F.N 0) (F.N 5) := by
  have H := tetS0126 F
  have e1 : tet x 0 1 2 6 = (1:ℝ) * tet x 1 2 0 6 := by tet_perm
  have h1 : 0 < tet x 1 2 0 6 * ((1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 : 0 < tet x 1 2 0 6 * ((-1:ℝ) * frameDet24 x) := by nlinarith [h1]
  exact edgeN F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2

public theorem edge16_15 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    orientSign x * Minimality.det3 (x 6 - x 1) (F.N 1) (F.N 5) < 0 := by
  have H := tetS0126 F
  have e1 : tet x 0 1 2 6 = (-1:ℝ) * tet x 1 6 0 2 := by tet_perm
  have h1 : 0 < tet x 1 6 0 2 * ((-1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 : 0 < tet x 1 6 0 2 * ((1:ℝ) * frameDet24 x) := by nlinarith [h1]
  exact edgeP F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2

public theorem edge23_67 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < orientSign x * Minimality.det3 (x 3 - x 2) (F.N 6) (F.N 7) := by
  have H := tetS2356 F
  have e1 : tet x 2 3 5 6 = (1:ℝ) * tet x 2 3 5 6 := by tet_perm
  have h1 : 0 < tet x 2 3 5 6 * ((1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 : 0 < tet x 2 3 5 6 * ((-1:ℝ) * frameDet24 x) := by nlinarith [h1]
  exact edgeN F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2

public theorem edge25_26 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < orientSign x * Minimality.det3 (x 5 - x 2) (F.N 2) (F.N 6) := by
  have H := tetS0235 F
  have e1 : tet x 0 2 3 5 = (-1:ℝ) * tet x 2 5 0 3 := by tet_perm
  have h1 : 0 < tet x 2 5 0 3 * ((-1:ℝ) * ((1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 : 0 < tet x 2 5 0 3 * ((-1:ℝ) * frameDet24 x) := by nlinarith [h1]
  exact edgeN F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2

public theorem edge26_57 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    orientSign x * Minimality.det3 (x 6 - x 2) (F.N 5) (F.N 7) < 0 := by
  have H := tetS1236 F
  have e1 : tet x 1 2 3 6 = (-1:ℝ) * tet x 2 6 1 3 := by tet_perm
  have h1 : 0 < tet x 2 6 1 3 * ((-1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 : 0 < tet x 2 6 1 3 * ((1:ℝ) * frameDet24 x) := by nlinarith [h1]
  exact edgeP F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2

public theorem edge34_38 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < orientSign x * Minimality.det3 (x 4 - x 3) (F.N 3) (F.N 8) := by
  have H := tetS0346 F
  have e1 : tet x 0 3 4 6 = (1:ℝ) * tet x 3 4 0 6 := by tet_perm
  have h1 : 0 < tet x 3 4 0 6 * ((1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 : 0 < tet x 3 4 0 6 * ((-1:ℝ) * frameDet24 x) := by nlinarith [h1]
  exact edgeN F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2

public theorem edge35_36 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    orientSign x * Minimality.det3 (x 5 - x 3) (F.N 3) (F.N 6) < 0 := by
  have H := tetS0235 F
  have e1 : tet x 0 2 3 5 = (1:ℝ) * tet x 3 5 0 2 := by tet_perm
  have h1 : 0 < tet x 3 5 0 2 * ((1:ℝ) * ((1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 : 0 < tet x 3 5 0 2 * ((1:ℝ) * frameDet24 x) := by nlinarith [h1]
  exact edgeP F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2

public theorem edge36_78 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    orientSign x * Minimality.det3 (x 6 - x 3) (F.N 7) (F.N 8) < 0 := by
  have H := tetS2346 F
  have e1 : tet x 2 3 4 6 = (-1:ℝ) * tet x 3 6 2 4 := by tet_perm
  have h1 : 0 < tet x 3 6 2 4 * ((-1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 : 0 < tet x 3 6 2 4 * ((1:ℝ) * frameDet24 x) := by nlinarith [h1]
  exact edgeP F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2

public theorem edge46_48 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < orientSign x * Minimality.det3 (x 6 - x 4) (F.N 4) (F.N 8) := by
  have H := tetS0346 F
  have e1 : tet x 0 3 4 6 = (1:ℝ) * tet x 4 6 0 3 := by tet_perm
  have h1 : 0 < tet x 4 6 0 3 * ((1:ℝ) * ((-1:ℝ) * frameDet24 x)) := by rw [e1] at H; nlinarith [H]
  have h2 : 0 < tet x 4 6 0 3 * ((-1:ℝ) * frameDet24 x) := by nlinarith [h1]
  exact edgeN F (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h2

/-! ### The two open edges of `Rim0234Orient34`, and the old two, as corollaries -/

private theorem det3_neg1_swap (e u v : ℝ³) :
    Minimality.det3 (-e) v u = Minimality.det3 e u v := by
  rw [det3_neg1, det3_perm23']; ring

/-- `Rim0234Orient34`, verbatim. -/
public theorem rim0234Orient34 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Rim0234Orient34 x F := by
  unfold Rim0234Orient34
  constructor
  · have h := edge34_38 F
    have h2 : Minimality.det3 (x 4 - x 3) (F.N 8) (F.N 3) = -Minimality.det3 (x 4 - x 3) (F.N 3) (F.N 8) :=
      det3_perm23' _ _ _
    rw [h2]; linarith
  · have h := edge04_34 F
    have h2 : Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) = Minimality.det3 (x 4 - x 0) (F.N 3) (F.N 4) := by
      rw [show x 0 - x 4 = -(x 4 - x 0) by abel]; exact det3_neg1_swap _ _ _
    rw [h2]; exact h

end Minimality.EdgeOrient24
