module

public import Minimality.Type29ChamberGA

/-!
# Type 29: transport of a depth comparison from the edge 34 to the line of the facets 012 and 1456

Letters `a = -a0`, `b = b0`, `h = h0`, `c = -a2`, `e = -b2`, `k = h2`; `U = x3 - x6`, `B = x4 - x6`, `C = x5 - x6`, `S = s + t - 1`, `g = 1 + c - k`.
`S (x2 - x1) = S k U - be B + va C`, `S (x0 - x1) = S h U - L0 B + N0 C`, `Q = k (x0 - x1) - h (x2 - x1)`, `S Q = -L B + N C`.
* `P = x3 - x4` (the edge 34) and `T` (the line of the facets 015 and 234): the rim 0143 at `T` and the exchange at `P` give `⟪C, P⟫ ≤ 0` and `⟪x2 - x0, P⟫ ≤ 0`
  (`rowsT`, `exchP`).
* `h g T = (h c + a (1 - k)) P + (a - h) (x2 - x3)`, `⟪Q, T⟫ ≤ 0 < ⟪Q, P⟫`; so `⟪x2 - x3, Q⟫ < 0` (`transport`).
* At the view `Q` (the line of the facets 012 and 1456) the rims 12365 and 12364 are available; one of them is unimodal (`rimA`, `rimB`).

The proof is due to Astra (A173, 12-20).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.Transport
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.SVC Minimality.SVCC Minimality.LexCell

/-- The guards of the 0143 comparison at `T`. -/
structure GuardT (a b h c e k s t : ℝ) : Prop where
  hg : 0 < 1 + c - k
  hah : h < a
  hHM : k * b + h * e < a * e + b * c
  hck : k ≤ c
  h4 : h * (1 + c) ≤ k * a
  hal : 0 < h * c + a * (1 - k)
  h3 : 0 < (1 + c - k) * (b - 1) + e * (a - h)
  h8 : 0 ≤ (1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k))

/-- The region of the transport argument: `GuardT` and the transverse inequalities. -/
structure RegionTr (a b h c e k s t : ℝ) : Prop extends GuardT a b h c e k s t where
  hs : 1 < s
  hhk : h < k
  hbe : 0 ≤ s * k - (1 - t) * c - s * e
  hva : 0 ≤ t * (c - k) - (s - 1) * e
  hbv : 0 < (s * k - (1 - t) * c - s * e) + (t * (c - k) - (s - 1) * e)
  hN0 : t * (c - k) - (s - 1) * e ≤ t * (a - h) + (s - 1) * b
  hN : 0 < k * (t * (a - h) + (s - 1) * b) - h * (t * (c - k) - (s - 1) * e)
  hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hrv : (t * (c - k) - (s - 1) * e) * (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) ≤
    (s * k - (1 - t) * c - s * e) * (k * (t * (a - h) + (s - 1) * b) - h * (t * (c - k) - (s - 1) * e))

section scalar
variable {a b h c e k s t : ℝ}

/-- The sign of `⟪Q, P⟫`: `u = ⟪U, P⟫`, `β = ⟪B, P⟫`, `γ = ⟪C, P⟫`, `be`, `va`, `L0`, `N0` the coefficients of `x2 - x1` and `x0 - x1`. -/
theorem qP_pos {S k h u β γ be va L0 N0 : ℝ} (hS : 0 < S) (hk : h < k) (hu : 0 < u) (hβ : β < 0) (hN0 : va ≤ N0)
    (hN : 0 < k * N0 - h * va) (hrv : va * (k * L0 - h * be) ≤ be * (k * N0 - h * va)) (hk0 : 0 < k)
    (hy : S * (k - h) * u + (L0 - be) * β + (va - N0) * γ ≤ 0) :
    0 < -(k * L0 - h * be) * β + (k * N0 - h * va) * γ := by
  by_contra hq
  push Not at hq
  have hkh := sub_pos.2 hk
  have j1 := mul_pos (mul_pos hk0 hN) (mul_pos (mul_pos hS hkh) hu)
  have j2 := mul_nonneg (mul_nonneg hk0.le (sub_nonneg.2 hN0)) (neg_nonneg.2 hq)
  have j3 := mul_nonneg (mul_nonneg hkh.le (sub_nonneg.2 hrv)) (neg_pos.2 hβ).le
  have j4 := mul_nonneg (mul_pos hk0 hN).le (neg_nonneg.2 hy)
  linarith

end scalar

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- `h g T`, on the line of the facets 015 and 234. -/
noncomputable def TT (x : Fin 7 → ℝ³) (a h c e k : ℝ) : ℝ³ :=
  (h * (1 + c - k)) • (x 3 - x 1) - (a * (1 + c - k)) • (x 4 - x 1) - (e * (a - h)) • (x 5 - x 1)

theorem rowsT (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (G : GuardT a b h c e k s t) :
    ⟪x 0 - x 1, TT x a h c e k⟫ ≤ 0 ∧ ⟪x 4 - x 1, TT x a h c e k⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫ := by
  have hK := H.x0F4
  have hah := sub_pos.2 G.hah
  have hY : Y N (a * (1 + c - k)) (e * (a - h)) (-(h * (1 + c - k))) = TT x a h c e k := by
    simp only [Y, TT]; module
  have key := row_gen N hN ha2 hb0 L 0 (v := ![a * (1 + c - k), e * (a - h), -(h * (1 + c - k))]) (d := ![-1, 1, 0]) (by
    intro i
    fin_cases i
    · left
      have j := mul_pos hK (add_pos (mul_pos H.hb G.hg) (mul_pos H.he hah))
      simp [rimSgn, ffp]; linarith
    · right
      constructor
      · simp [rimSgn, ffp]; exact le_of_eq (by ring)
      · simp [rimSgn, ffp]; exact H.hh
    · left
      have j := mul_pos G.hal H.x4F2
      simp [rimSgn, ffp]; linarith
    · left
      have j := mul_pos H.ha G.h3
      simp [rimSgn, ffp]; linarith
    · right
      constructor
      · have j := mul_nonneg H.he.le (sub_nonneg.2 G.h4)
        simp [rimSgn, ffp]; linarith
      · simp [rimSgn, ffp]; exact H.hk
    · left
      simp [rimSgn, ffp]; exact mul_pos H.hh G.hg
    · right
      constructor
      · simp [rimSgn, ffp]; exact le_of_eq (by ring)
      · simp [rimSgn, ffp]; linarith [H.he, G.hg]
    · left
      have j := mul_pos hah H.x2F7
      simp [rimSgn, ffp]; linarith
    · right
      constructor
      · have j := G.h8
        simp [rimSgn, ffp]; linarith
      · simp [rimSgn, ffp]; linarith [H.hst])
  have r0 := key 0
  have r1 := key 1
  have r3 := key 3
  simp only [rimPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hY] at r0 r1 r3
  refine ⟨?_, ?_, r3⟩
  · rw [← neg_sub (x 1) (x 0), inner_neg_left]; linarith
  · rw [← neg_sub (x 1) (x 4), inner_neg_left]; linarith

/-- **The exchange at `P = x3 - x4`**: the 0143 comparison at `T` puts `x0` above `x5`. -/
theorem exchP (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (L : Lt N a b h c e k s t)
    (H : Cvx a b h c e k s t) (hs : 1 < s) (G : GuardT a b h c e k s t) (hT : 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫) :
    ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0 := by
  obtain ⟨E1, E2, E3⟩ := Exchange.exchange N hN hOB (by linarith [L.ha, L.hh, G.hah])
    (by have := G.hHM; rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk] at this; linarith)
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hbp : ⟪x 4 - x 6, x 3 - x 4⟫ < 0 := by
    have e1 : x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) := by module
    have j : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
    rw [e1, inner_sub_right, real_inner_comm]; linarith [hOB.1]
  have r5 : (s + t - 1) • (x 5 - x 1) = (s - 1) • (x 5 - x 6) - s • (x 4 - x 6) := by
    rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have r0 : (1 + c - k) • (x 0 - x 5) = TT x a h c e k + ((1 + c - k) * (b - 1) + e * (a - h)) • (x 5 - x 1) := by
    unfold TT
    rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have up : 0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫ → ⟪x 5, x 3 - x 4⟫ < ⟪x 0, x 3 - x 4⟫ := by
    intro hc
    have h5 := congrArg (fun y => ⟪y, x 3 - x 4⟫) r5
    simp only [inner_sub_left, real_inner_smul_left] at h5
    simp only [inner_sub_left] at hc hbp
    have j5 : 0 < ⟪x 5, x 3 - x 4⟫ - ⟪x 1, x 3 - x 4⟫ := by
      refine pos_of_mul_pos_right (a := s + t - 1) ?_ hsg.le
      linarith [mul_nonneg (sub_pos.2 hs).le hc, mul_pos H.hs (neg_pos.2 hbp)]
    have h0 := congrArg (fun y => ⟪y, x 3 - x 4⟫) r0
    simp only [inner_add_left, real_inner_smul_left] at h0
    rw [real_inner_comm (x 3 - x 4) (TT x a h c e k), inner_sub_left (x 0), inner_sub_left (x 5)] at h0
    have j0 : 0 < ⟪x 0, x 3 - x 4⟫ - ⟪x 5, x 3 - x 4⟫ := by
      refine pos_of_mul_pos_right (a := 1 + c - k) ?_ G.hg.le
      linarith [mul_pos G.h3 j5]
    linarith
  rw [inner_sub_left (x 2)]
  rcases lt_trichotomy ⟪x 5 - x 6, x 3 - x 4⟫ 0 with hc | hc | hc
  · exact ⟨hc.le, by linarith [E2 hc]⟩
  · refine ⟨hc.le, ?_⟩
    by_contra hn
    push Not at hn
    exact E3 hc ⟨up hc.ge, by linarith⟩
  · linarith [E1 hc, up hc.le]


/-- `S (x0 - x1)` in the corner frame. -/
theorem frame0 (N : NF29 x) (L : Lt N a b h c e k s t) : (s + t - 1) • (x 0 - x 1) =
    ((s + t - 1) * h) • (x 3 - x 6) - (s * (b + h) - (1 - t) * a) • (x 4 - x 6) + (t * (a - h) + (s - 1) * b) • (x 5 - x 6) := by
  rw [L.ha, L.hb, L.hh, L.hs, L.ht, N.x0, N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module

/-- `S (x2 - x1)` in the corner frame. -/
theorem frame2 (N : NF29 x) (L : Lt N a b h c e k s t) : (s + t - 1) • (x 2 - x 1) =
    ((s + t - 1) * k) • (x 3 - x 6) - (s * k - (1 - t) * c - s * e) • (x 4 - x 6) + (t * (c - k) - (s - 1) * e) • (x 5 - x 6) := by
  rw [L.hc, L.he, L.hk, L.hs, L.ht, N.x1, N.x2, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module

/-- `k x0 - h x2` (origin `x1`), on the line of the facets 012 and 1456. -/
noncomputable def QQ (x : Fin 7 → ℝ³) (h k : ℝ) : ℝ³ := k • (x 0 - x 1) - h • (x 2 - x 1)

theorem frameQ (N : NF29 x) (L : Lt N a b h c e k s t) : (s + t - 1) • QQ x h k =
    (k * (t * (a - h) + (s - 1) * b) - h * (t * (c - k) - (s - 1) * e)) • (x 5 - x 6) -
      (k * (s * (b + h) - (1 - t) * a) - h * (s * k - (1 - t) * c - s * e)) • (x 4 - x 6) := by
  have h0 := frame0 N L
  have h2 := frame2 N L
  unfold QQ
  rw [smul_sub, smul_comm _ k, smul_comm _ h, h0, h2]; module

/-- **Transport**: `x2` is below `x3` at the view `Q`. -/
theorem transport (N : NF29 x) (hOB : OB6 x) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (R : RegionTr a b h c e k s t) (h0 : ⟪x 0 - x 1, TT x a h c e k⟫ ≤ 0) (h4 : ⟪x 4 - x 1, TT x a h c e k⟫ ≤ 0)
    (h34 : 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫) (hy : ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0) : ⟪x 2 - x 3, QQ x h k⟫ < 0 := by
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hah := sub_pos.2 R.hah
  have hbb : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have huu : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have eP : x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) := by module
  have hbp : ⟪x 4 - x 6, x 3 - x 4⟫ < 0 := by rw [eP, inner_sub_right, real_inner_comm]; linarith [hOB.1]
  have hup : 0 < ⟪x 3 - x 6, x 3 - x 4⟫ := by rw [eP, inner_sub_right]; linarith [hOB.1]
  -- `⟪Q, P⟫ > 0`
  have f0 := congrArg (fun y => ⟪y, x 3 - x 4⟫) (frame0 N L)
  have f2 := congrArg (fun y => ⟪y, x 3 - x 4⟫) (frame2 N L)
  have fQ := congrArg (fun y => ⟪y, x 3 - x 4⟫) (frameQ N L)
  simp only [inner_add_left, inner_sub_left _ _ (x 3 - x 4), real_inner_smul_left] at f0 f2 fQ
  simp only [inner_sub_left _ _ (x 3 - x 4)] at hbp hup hy
  have hqP : 0 < ⟪QQ x h k, x 3 - x 4⟫ := by
    refine pos_of_mul_pos_right (a := s + t - 1) ?_ hsg.le
    rw [fQ]
    have j := qP_pos (S := s + t - 1) (k := k) (h := h) (L0 := s * (b + h) - (1 - t) * a) (be := s * k - (1 - t) * c - s * e)
      (γ := ⟪x 5, x 3 - x 4⟫ - ⟪x 6, x 3 - x 4⟫) hsg R.hhk hup hbp R.hN0 R.hN
      (by linarith [R.hrv]) H.hk (by
        have := mul_nonneg hsg.le (neg_nonneg.2 hy)
        linarith)
    linarith
  -- `⟪Q, T⟫ ≤ 0`
  have hqT : ⟪QQ x h k, TT x a h c e k⟫ ≤ 0 := by
    have r0 : x 0 - x 1 = h • (x 3 - x 1) - a • (x 4 - x 1) + b • (x 5 - x 1) := by
      rw [L.ha, L.hb, L.hh, N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have r2 : x 2 - x 1 = k • (x 3 - x 1) - c • (x 4 - x 1) - e • (x 5 - x 1) := by
      rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have g0 := congrArg (fun y => ⟪y, TT x a h c e k⟫) r0
    have g2 := congrArg (fun y => ⟪y, TT x a h c e k⟫) r2
    have e3 : x 3 - x 1 = (x 3 - x 4) + (x 4 - x 1) := by module
    rw [e3] at g0 g2
    unfold QQ
    simp only [inner_add_left, inner_sub_left _ (_ • _), real_inner_smul_left] at g0 g2 ⊢
    set z0 := ⟪x 0 - x 1, TT x a h c e k⟫
    set z2 := ⟪x 2 - x 1, TT x a h c e k⟫
    set z4 := ⟪x 4 - x 1, TT x a h c e k⟫
    set z5 := ⟪x 5 - x 1, TT x a h c e k⟫
    set y3 := ⟪x 3 - x 4, TT x a h c e k⟫
    have h5 : z5 ≤ 0 := by
      have j : 0 ≤ b * -z5 := by linarith [mul_nonneg H.hh.le h34, mul_nonneg hah.le (neg_nonneg.2 h4)]
      linarith [nonneg_of_mul_nonneg_right j H.hb]
    have h2 : 0 ≤ z2 := by
      linarith [mul_nonneg H.hk.le h34, mul_nonneg (sub_nonneg.2 R.hck) (neg_nonneg.2 h4), mul_nonneg H.he.le (neg_nonneg.2 h5)]
    linarith [mul_nonneg H.hk.le (neg_nonneg.2 h0), mul_nonneg H.hh.le h2]
  have r4 : TT x a h c e k = (h * c + a * (1 - k)) • (x 3 - x 4) + (a - h) • (x 2 - x 3) := by
    unfold TT
    rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
  rw [r4, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hqT
  have j : 0 < (a - h) * -⟪QQ x h k, x 2 - x 3⟫ := by linarith [mul_pos R.hal hqP]
  rw [real_inner_comm]
  linarith [pos_of_mul_pos_right j hah.le]

/-- `Q` in the edges at `x1` of the facet 1456. -/
theorem QQ_eq (N : NF29 x) (L : Lt N a b h c e k s t) :
    QQ x h k = (k * a - h * c) • (x 1 - x 4) + (k * b + h * e) • (x 5 - x 1) := by
  unfold QQ
  rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk, N.x0, N.x1, N.x2, N.x4, N.x5]; simp only [nfP]; module

/-- The outward facings at `Q`. -/
theorem facQ (N : NF29 x) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionTr a b h c e k s t) :
    ⟪(s0x_fac29 N.facets).N 0, QQ x h k⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N 1, QQ x h k⟫ ∧ 0 < ⟪(s0x_fac29 N.facets).N 2, QQ x h k⟫ ∧
    0 < ⟪(s0x_fac29 N.facets).N 3, QQ x h k⟫ ∧ ⟪(s0x_fac29 N.facets).N 4, QQ x h k⟫ < 0 ∧ ⟪(s0x_fac29 N.facets).N 5, QQ x h k⟫ = 0 ∧
    ⟪(s0x_fac29 N.facets).N 6, QQ x h k⟫ < 0 ∧ ⟪(s0x_fac29 N.facets).N 7, QQ x h k⟫ < 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N 8, QQ x h k⟫ := by
  have hD := stageG_D2pos N
  have hK := H.x0F4
  have hJ : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have e0 : ∀ i, ⟪(s0x_fac29 N.facets).N i, QQ x h k⟫ =
      (k * a - h * c) * ⟪(s0x_fac29 N.facets).N i, x 1 - x 4⟫ + (k * b + h * e) * ⟪(s0x_fac29 N.facets).N i, x 5 - x 1⟫ := by
    intro i; rw [QQ_eq N L, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hkh := sub_pos.2 R.hhk
  have hF3 : 0 < (k * a - h * c) * (1 - b - h) + (k * b + h * e) * a := by linarith [mul_pos H.hh H.x2F3, mul_pos hkh H.ha]
  have hF2 : 0 < (k - h) * (a * e + b * c) := mul_pos hkh (add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc))
  have hF6 := mul_pos hK H.he
  have hF6' := mul_pos hJ R.hg
  have hF7 := mul_pos hK H.ht
  have hF7' := mul_pos hJ (sub_pos.2 R.hs)
  have hL := R.hL
  have E := L.ha; have E1 := L.hb; have E2 := L.hh; have E3 := L.hc; have E4 := L.he; have E5 := L.hk; have E6 := L.hs; have E7 := L.ht
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e0, facing_eq, facing_eq, slk_012, slk_012, slk_012]; simp; rw [E, E1, E2, E3, E4, E5]; ring
  · rw [e0, facing_eq, facing_eq, slk_015, slk_015, slk_015]
    refine lt_of_lt_of_eq (mul_pos hD (mul_pos H.hh hK)) ?_
    simp; rw [E, E2, E3, E5]; ring
  · rw [e0, facing_eq, facing_eq, slk_023, slk_023, slk_023]
    refine lt_of_lt_of_eq (mul_pos hD hF2) ?_
    simp; rw [E, E1, E2, E3, E4, E5]; ring
  · rw [e0, facing_eq, facing_eq, slk_035, slk_035, slk_035]
    refine lt_of_lt_of_eq (mul_pos hD hF3) ?_
    simp; rw [E, E1, E2, E3, E4, E5]; ring
  · rw [e0, facing_eq, facing_eq, slk_124, slk_124, slk_124]
    refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos hD (mul_pos H.hk hJ)))
    simp; rw [← E5]; ring
  · rw [e0, facing_eq, facing_eq, slk_1456, slk_1456, slk_1456]; simp
  · rw [e0, facing_eq, facing_eq, slk_234, slk_234, slk_234]
    refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos hD (add_pos hF6 hF6')))
    simp; rw [E, E1, E2, E3, E4, E5]; ring
  · rw [e0, facing_eq, facing_eq, slk_346, slk_346, slk_346]
    refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos hD (add_pos hF7 hF7')))
    simp; rw [E, E1, E2, E3, E4, E5, E6, E7]; ring
  · rw [e0, facing_eq, facing_eq, slk_356, slk_356, slk_356]
    refine lt_of_lt_of_eq (mul_pos hD hL) ?_
    simp; rw [E, E1, E2, E3, E4, E5, E6, E7]; ring

/-- The rim 12365 at `Q`: `x2 < x3 < x6 < x5`, where `x3 < x6` may come from the tilt `d`. -/
theorem rimA (N : NF29 x) {q d : ℝ³} (f0 : ⟪(s0x_fac29 N.facets).N 0, q⟫ = 0) (f1 : 0 < ⟪(s0x_fac29 N.facets).N 1, q⟫)
    (f2 : 0 < ⟪(s0x_fac29 N.facets).N 2, q⟫) (f3 : 0 < ⟪(s0x_fac29 N.facets).N 3, q⟫) (f4 : ⟪(s0x_fac29 N.facets).N 4, q⟫ < 0)
    (f5 : ⟪(s0x_fac29 N.facets).N 5, q⟫ = 0) (f6 : ⟪(s0x_fac29 N.facets).N 6, q⟫ < 0) (f7 : ⟪(s0x_fac29 N.facets).N 7, q⟫ < 0)
    (f8 : 0 < ⟪(s0x_fac29 N.facets).N 8, q⟫) (d0 : 0 < ⟪(s0x_fac29 N.facets).N 0, d⟫) (d5 : ⟪(s0x_fac29 N.facets).N 5, d⟫ = 0)
    (z23 : ⟪x 2, q⟫ < ⟪x 3, q⟫) (z36 : ⟪x 3, q⟫ < ⟪x 6, q⟫ ∨ ⟪x 3, q⟫ = ⟪x 6, q⟫ ∧ ⟪x 3, d⟫ < ⟪x 6, d⟫)
    (z65 : ⟪x 6, q⟫ < ⟪x 5, q⟫) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![1, 2, 3, 6, 5] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![1, 2, 3, 6, 5] : Fin 5 → Fin 7) := by decide
        exact h) (U := {0, 1, 2, 3, 8}) (Dn := {4, 5, 6, 7})
    (by unfold S0xCycUD; decide) q d (x 3 - x 1)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl f1
        | exact Or.inl f2
        | exact Or.inl f3
        | exact Or.inl f8
        | exact Or.inr ⟨f0, Or.inl d0⟩)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl (neg_pos.2 f4)
        | exact Or.inl (neg_pos.2 f6)
        | exact Or.inl (neg_pos.2 f7)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact f5, Or.inr ⟨by rw [neg_eq_zero]; exact d5, neg_pos.2 (edge_neg F _ (by decide) (by decide))⟩⟩)
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have t3 := key_tilt m3
      have t4 := key_tilt m4
      have m1 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m1
      have m2 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m2
      have m3 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m3
      have m4 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m4
      simp at m1 m2 m3 m4 t3 t4
      rcases z36 with z | ⟨z, z'⟩
      · linarith
      · first
          | linarith
          | linarith [t3 z.symm]
          | linarith [t4 z.symm]

/-- The rim 12364 at `Q`: `x1 < x2`, `x4 < x6 < x3`, where `x6 < x3` may come from the tilt `d`. -/
theorem rimB (N : NF29 x) {q d : ℝ³} (f0 : ⟪(s0x_fac29 N.facets).N 0, q⟫ = 0) (f1 : 0 < ⟪(s0x_fac29 N.facets).N 1, q⟫)
    (f2 : 0 < ⟪(s0x_fac29 N.facets).N 2, q⟫) (f3 : 0 < ⟪(s0x_fac29 N.facets).N 3, q⟫) (f4 : ⟪(s0x_fac29 N.facets).N 4, q⟫ < 0)
    (f5 : ⟪(s0x_fac29 N.facets).N 5, q⟫ = 0) (f6 : ⟪(s0x_fac29 N.facets).N 6, q⟫ < 0) (f7 : ⟪(s0x_fac29 N.facets).N 7, q⟫ < 0)
    (f8 : 0 < ⟪(s0x_fac29 N.facets).N 8, q⟫) (d0 : 0 < ⟪(s0x_fac29 N.facets).N 0, d⟫) (d5 : ⟪(s0x_fac29 N.facets).N 5, d⟫ = 0)
    (z12 : ⟪x 1, q⟫ < ⟪x 2, q⟫) (z63 : ⟪x 6, q⟫ < ⟪x 3, q⟫ ∨ ⟪x 6, q⟫ = ⟪x 3, q⟫ ∧ ⟪x 6, d⟫ < ⟪x 3, d⟫)
    (z46 : ⟪x 4, q⟫ < ⟪x 6, q⟫) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![1, 2, 3, 6, 4] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![1, 2, 3, 6, 4] : Fin 5 → Fin 7) := by decide
        exact h) (U := {0, 1, 2, 3, 5, 8}) (Dn := {4, 6, 7})
    (by unfold S0xCycUD; decide) q d (x 1 - x 3)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl f1
        | exact Or.inl f2
        | exact Or.inl f3
        | exact Or.inl f8
        | exact Or.inr ⟨f0, Or.inl d0⟩
        | exact Or.inr ⟨f5, Or.inr ⟨d5, edge_pos F _ (by decide) (by decide)⟩⟩)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl (neg_pos.2 f4)
        | exact Or.inl (neg_pos.2 f6)
        | exact Or.inl (neg_pos.2 f7))
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have t2 := key_tilt m2
      have t4 := key_tilt m4
      have m1 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m1
      have m2 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m2
      have m3 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m3
      have m4 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m4
      simp at m1 m2 m3 m4 t2 t4
      rcases z63 with z | ⟨z, z'⟩
      · linarith
      · first
          | linarith
          | linarith [t2 z.symm]
          | linarith [t4 z.symm]

/-- **No Nopert in the region `RegionTr`.** -/
theorem tr_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (hZ : ¬ Z29 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionTr a b h c e k s t) : False := by
  obtain ⟨h0, h4, h34⟩ := rowsT N hN ha2 hb0 L H R.toGuardT
  obtain ⟨hC, hy⟩ := exchP N hN hOB L H R.hs R.toGuardT h34
  have h23 := transport N hOB L H R h0 h4 h34 hy
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hbb : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hcc : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hL : 0 < k * (s * (b + h) - (1 - t) * a) - h * (s * k - (1 - t) * c - s * e) := by linarith [R.hL]
  have hNn := R.hN
  have hβ : ⟪x 4 - x 6, QQ x h k⟫ < 0 := by
    have f := congrArg (fun y => ⟪x 4 - x 6, y⟫) (frameQ N L)
    simp only [inner_sub_right _ (_ • _), real_inner_smul_right] at f
    refine neg_of_mul_neg_right (a := s + t - 1) ?_ hsg.le
    rw [f]
    linarith [mul_pos hL hbb, mul_nonneg hNn.le (neg_nonneg.2 hOB.2.2)]
  have hγ : 0 < ⟪x 5 - x 6, QQ x h k⟫ := by
    have f := congrArg (fun y => ⟪x 5 - x 6, y⟫) (frameQ N L)
    simp only [inner_sub_right _ (_ • _), real_inner_smul_right] at f
    refine pos_of_mul_pos_right (a := s + t - 1) ?_ hsg.le
    rw [f, real_inner_comm (x 4 - x 6) (x 5 - x 6)]
    linarith [mul_pos hNn hcc, mul_nonneg hL.le (neg_nonneg.2 hOB.2.2)]
  have h12 : 0 ≤ ⟪x 3 - x 6, QQ x h k⟫ → ⟪x 1, QQ x h k⟫ < ⟪x 2, QQ x h k⟫ := by
    intro hu
    have f := congrArg (fun y => ⟪y, QQ x h k⟫) (frame2 N L)
    simp only [inner_add_left, inner_sub_left (_ • _), real_inner_smul_left] at f
    have j1 := mul_nonneg (mul_pos hsg H.hk).le hu
    have j2 := mul_nonneg R.hbe (neg_pos.2 hβ).le
    have j3 := mul_nonneg R.hva hγ.le
    have j4 : 0 < (s + t - 1) * ⟪x 2 - x 1, QQ x h k⟫ := by
      rw [f]
      rcases R.hbe.lt_or_eq with hb | hb
      · linarith [mul_pos hb (neg_pos.2 hβ)]
      · have hv : 0 < t * (c - k) - (s - 1) * e := by linarith [R.hbv]
        linarith [mul_pos hv hγ]
    have j5 := pos_of_mul_pos_right j4 hsg.le
    rw [inner_sub_left] at j5
    linarith
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ := facQ N L H R
  set F := s0x_fac29 N.facets with hF
  have d40 : 0 < ⟪F.N 0, x 1 - x 4⟫ := edge_pos F 0 (by decide) (by decide)
  have d50 : 0 < ⟪F.N 0, x 1 - x 5⟫ := edge_pos F 0 (by decide) (by decide)
  have d45 : ⟪F.N 5, x 1 - x 4⟫ = 0 := edge_zero F 5 (by decide) (by decide)
  have d55 : ⟪F.N 5, x 1 - x 5⟫ = 0 := edge_zero F 5 (by decide) (by decide)
  have z23 : ⟪x 2, QQ x h k⟫ < ⟪x 3, QQ x h k⟫ := by rw [inner_sub_left] at h23; linarith
  have z46 : ⟪x 4, QQ x h k⟫ < ⟪x 6, QQ x h k⟫ := by rw [inner_sub_left] at hβ; linarith
  have z65 : ⟪x 6, QQ x h k⟫ < ⟪x 5, QQ x h k⟫ := by rw [inner_sub_left] at hγ; linarith
  have fin : LexAny29 F → False := fun hX => hN.2 (Minimality.Gen.lexAny_isRupert F N.inj hX)
  have e36 : ∀ y : ℝ³, ⟪x 3 - x 6, y⟫ = ⟪x 3, y⟫ - ⟪x 6, y⟫ := fun y => inner_sub_left _ _ _
  -- a tilt of the base plane that separates `x3` from `x6`
  have tie : ∀ d : ℝ³, 0 < ⟪F.N 0, d⟫ → ⟪F.N 5, d⟫ = 0 → ⟪x 3 - x 6, QQ x h k⟫ = 0 → ⟪x 3 - x 6, d⟫ = 0 := by
    intro d hd0 hd5 hu
    have hu' := h12 hu.ge
    by_contra hne
    rw [e36] at hu hne
    rcases lt_or_gt_of_ne hne with hd | hd
    · exact fin (rimA N f0 f1 f2 f3 f4 f5 f6 f7 f8 hd0 hd5 z23 (Or.inr ⟨by linarith, by linarith⟩) z65)
    · exact fin (rimB N f0 f1 f2 f3 f4 f5 f6 f7 f8 hd0 hd5 hu' (Or.inr ⟨by linarith, by linarith⟩) z46)
  rcases lt_trichotomy ⟪x 3 - x 6, QQ x h k⟫ 0 with hu | hu | hu
  · exact fin (rimA N f0 f1 f2 f3 f4 f5 f6 f7 f8 d40 d45 z23 (Or.inl (by rw [e36] at hu; linarith)) z65)
  · have g4 := tie _ d40 d45 hu
    have g5 := tie _ d50 d55 hu
    have r4 : x 4 - x 6 = (s - 1) • (x 1 - x 4) + t • (x 1 - x 5) := by
      rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have r5 : x 5 - x 6 = s • (x 1 - x 4) + (t - 1) • (x 1 - x 5) := by
      rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have hUB : ⟪x 3 - x 6, x 4 - x 6⟫ = 0 := by rw [r4, inner_add_right, real_inner_smul_right, real_inner_smul_right, g4, g5]; ring
    have hUC : ⟪x 3 - x 6, x 5 - x 6⟫ = 0 := by rw [r5, inner_add_right, real_inner_smul_right, real_inner_smul_right, g4, g5]; ring
    refine hZ ⟨hUB, hUC, le_antisymm hOB.2.2 ?_⟩
    have eP : x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) := by module
    rw [eP, inner_sub_right, real_inner_comm, hUC, real_inner_comm (x 4 - x 6)] at hC
    linarith
  · exact fin (rimB N f0 f1 f2 f3 f4 f5 f6 f7 f8 d40 d45 (h12 hu.le) (Or.inl (by rw [e36] at hu; linarith)) z46)

/-- `RegionTr` in the letters of the normal form. -/
def RegionTrN (N : NF29 x) : Prop := RegionTr (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem regionTr_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x) (hZ : ¬ Z29 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) :
    ¬ RegionTrN N := fun R =>
  tr_false N hN hOB hZ ha2 hb0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N ha2 hb0) R

end geom

/-- The open statement `ChamberGA.StageGOpen29Q28` without the region of the transport argument. -/
def StageGOpen29Q29 : Prop :=
  ∀ {x : Fin 7 → ℝ³} {N : NF29 x}, IsNopert (univ.image x) → CapSandwichHole29 N →
    ForwardArcResidual29 N → WallAdjacentResidual29 N → ¬ StageGCells N → EdgeTieResid N → N.t < 1 →
      N.a2 + N.h2 ≤ 1 → ¬ RegionSlidePerp N → ¬ RegionExtent N → ¬ CertTree.CertN N → ¬ Exchange.RegionExchN N → ¬ Region34N N →
        ¬ Region34BN N → ¬ Region34CN N → Triangle.NoTriangle N → Triangle.WallKN N → ¬ RimW.RegionW1N N → ¬ RimW.RegionW2N N →
          ¬ RimV.RegionW3N N → ¬ RimX.RegionW4N N → ¬ PRows.RegionW5N N → ¬ RimE.RegionW6N N → ¬ RimF.RegionW7N N → ¬ RimG.RegionW8N N → Angle34.Angle34N x N → ¬ RimH.RegionW9N N → Edge36.Edge36N N → Edge56.Edge56N N → ¬ Plane356.RegionW10N N → Planes.P1456N N → Planes.P356N N → ¬ Rim0235.RegionW11N N → ¬ Rim0143.RegionW12N N → ¬ Two356.RegionW13N N → ¬ Rim03415.RegionW14N N → ¬ Rim03415B.RegionW15N N → ¬ Edge23.WallJ23N N → Chamber.WallsN N → ChamberMH.WallMHN N → ChamberHA.WallHAN N → TieS1.WallS1N x N → ChamberGA.WallGAN N → ¬ RegionTrN N → False

theorem stageGOpen29Q28_of_Q29 (hQ : StageGOpen29Q29) : ChamberGA.StageGOpen29Q28 := by
  intro x N hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG
  have hD := hS.1.1.stageGDomain
  exact hQ hI hS hA hW hC hT ht ha hR hE hY hZ h34 h34B h34C hT3 hK hW1 hW2 hW3 hW4 hW5 hW6 hW7 hW8 hA34 hW9 hE36 hE56 hW10 hP1 hP2 hW11 hW12 hW13 hW14 hW15 hJ23 hWs hWM hWA hWS hWG
    (regionTr_false N hI hD.hOB hD.hZ hD.ha2 hD.hb0)

end Minimality.H29.Transport
