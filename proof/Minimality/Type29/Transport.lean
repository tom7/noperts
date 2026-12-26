module

public import MathlibSubset
public import Minimality.Type29.Planes
public import Minimality.Type29.RimH

/-!
# Type 29: transport of a depth comparison from the edge 34, and pentagons on a segment of views

Letters `a = -a0`, `b = b0`, `h = h0`, `c = -a2`, `e = -b2`, `k = h2`; `U = x3 - x6`, `B = x4 - x6`, `C = x5 - x6`, `S = s + t - 1`, `g = 1 + c - k`, `w = e (a - h) / (h g)`.
* `P = x3 - x4` (the edge 34), `T` the line of the facets 015 and 234, `Q` the line of the facets 012 and 1456; `S Q = N C - L B` (`frameQ`).
* The rims 0143 (`1 ≤ b + h w`, `rowsT`) or 1435 (`b + h w < 1`, `rowsT'`) at `T` and the exchange at `P` give `⟪Q, P⟫ > 0` (`qP_pos`).
* `h g T = (h c + a (1 - k)) P + (a - h) (x2 - x3)`.  So `⟪x2 - x3, Q⟫ < 0`: by `⟪Q, T⟫ ≤ 0` in the first case (`qT_of`, `below`), by two endpoint inequalities and the rim 02365 at `x5 - x1` in the second (`belowB`).
* At `W = C - l B`, `0 < l < L / N`, only the facet 1456 is edge-on, and the rims 12365 and 12364 are available.  If both fail, then (`moving`):
  `x3 < x2` gives `x3 ≤ x6` and `x1 ≤ x2`;  `x2 < x3` gives `x6 ≤ x3` and `x2 ≤ x1`.
* `x2 - x3` changes sign on the segment (`rowsC` at `C`, the rim 1235).  At the zero, `x1`, `x2`, `x3`, `x6` are equally deep, which is impossible if `t c ≠ s e` (`endgame`).
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.RimCerts

namespace Minimality.H29.Transport
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.SVC Minimality.SVCC Minimality.LexCell

/-- The guards at `T`, the line of the facets 015 and 234 (common to both cases). -/
structure GuardT (a b h c e k s t : ℝ) : Prop where
  hs : 1 < s
  ht1 : t < 1
  hg : 0 < 1 + c - k
  hhk : h < k
  hah : h < a
  hHM : k * b + h * e < a * e + b * c
  hck : k ≤ c
  h4 : h * (1 + c) ≤ k * a
  hal : 0 < h * c + a * (1 - k)
  h8 : 0 ≤ (1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k))

/-- The guards for `m = b + h w < 1`.  `E0 > 0` and `ER > 0` are the two endpoint inequalities. -/
structure GuardB (a b h c e k s t : ℝ) : Prop where
  hq : a * (1 - k) - c * (1 - h) ≤ 0
  hE0 : 0 < (s - 1) * (h * c + a * (1 - k)) * (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) -
    (k * a - h * c) * ((1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k)))
  hER : s * (h * ((1 + c - k) * b + e * (a - h))) ≤ (1 - t) * (1 + c - k) * (k * a - h * c) + s * e * (k * a - h * (1 + c)) ∨
    0 < s * ((s - 1) * (h * c + a * (1 - k)) * (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) -
        (k * a - h * c) * ((1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k)))) *
      ((s - 1) * (h * ((1 + c - k) * b + e * (a - h))) + (t * (1 + c - k) * (k * a - h * c) - (s - 1) * e * (k * a - h * (1 + c)))) +
      (s - 1) * ((k * a - h * c) * ((s + t - 1) * (h * (1 + c - k)) + ((1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k)))) -
        s * (h * c + a * (1 - k)) * (t * (k * a - h * c) + (s - 1) * (k * b + h * e))) *
      (s * (h * ((1 + c - k) * b + e * (a - h))) - ((1 - t) * (1 + c - k) * (k * a - h * c) + s * e * (k * a - h * (1 + c))))

/-- The region: the guards at `T`, one of the two cases of the transport, and one of the two cases of the endgame. -/
structure RegionTr (a b h c e k s t : ℝ) : Prop extends GuardT a b h c e k s t where
  hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)
  hm : 0 ≤ (1 + c - k) * (b - 1) + e * (a - h) ∨ (1 + c - k) * (b - 1) + e * (a - h) < 0 ∧ GuardB a b h c e k s t
  hii : (0 ≤ s * k - (1 - t) * c - s * e ∧ 0 ≤ t * (c - k) - (s - 1) * e ∧ 0 < (s * k - (1 - t) * c - s * e) + (t * (c - k) - (s - 1) * e)) ∨
    (t * c ≠ s * e ∧ 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)))

section scalar

theorem aff_near {A B C D : ℝ} (hA : A < 0) (hC : C < 0) : ∃ τ, 0 < τ ∧ τ < 1 ∧ A + τ * B < 0 ∧ C + τ * D < 0 := by
  have h1 : ∀ {A B : ℝ}, A < 0 → ∀ τ, 0 < τ → τ ≤ -A / (2 * (|B| + 1)) → A + τ * B < 0 := by
    intro A B hA τ h0 h
    have hB : 0 < |B| + 1 := by positivity
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self B) h0.le]
  have p1 : 0 < -A / (2 * (|B| + 1)) := div_pos (neg_pos.2 hA) (by positivity)
  have p2 : 0 < -C / (2 * (|D| + 1)) := div_pos (neg_pos.2 hC) (by positivity)
  refine ⟨min (1 / 2) (min (-A / (2 * (|B| + 1))) (-C / (2 * (|D| + 1)))), by positivity, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_, ?_⟩
  · exact h1 hA _ (by positivity) ((min_le_right _ _).trans (min_le_left _ _))
  · exact h1 hC _ (by positivity) ((min_le_right _ _).trans (min_le_right _ _))

end scalar

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- `h g T`, on the line of the facets 015 and 234. -/
noncomputable def TT (x : Fin 7 → ℝ³) (a h c e k : ℝ) : ℝ³ :=
  (h * (1 + c - k)) • (x 3 - x 1) - (a * (1 + c - k)) • (x 4 - x 1) - (e * (a - h)) • (x 5 - x 1)

/-- The rim 0143 at `T`, for `1 ≤ m = b + h w`. -/
theorem rowsT (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (G : GuardT a b h c e k s t)
    (h3 : 0 ≤ (1 + c - k) * (b - 1) + e * (a - h)) :
    ⟪x 0 - x 1, TT x a h c e k⟫ ≤ 0 ∧ ⟪x 4 - x 1, TT x a h c e k⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫ := by
  have hK := H.x0F4
  have hah := sub_pos.2 G.hah
  have han : 0 < a + (1 - b - h) := by rw [L.ha, L.hb, L.hh]; linarith [N.t345_0]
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
    · right
      constructor
      · have j := mul_nonneg H.ha.le h3
        simp [rimSgn, ffp]; linarith
      · simp [rimSgn, ffp]; linarith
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

/-- The rim 1435 at `T`, for `m < 1`. -/
theorem rowsT' (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (G : GuardT a b h c e k s t)
    (h3 : (1 + c - k) * (b - 1) + e * (a - h) < 0) :
    ⟪x 4 - x 1, TT x a h c e k⟫ ≤ 0 ∧ ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0 ∧ 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫ := by
  have hK := H.x0F4
  have hah := sub_pos.2 G.hah
  have ht0 := sub_pos.2 G.ht1
  have hY : Y N (a * (1 + c - k)) (e * (a - h)) (-(h * (1 + c - k))) = TT x a h c e k := by
    simp only [Y, TT]; module
  have key := row_gen N hN ha2 hb0 L 2 (v := ![a * (1 + c - k), e * (a - h), -(h * (1 + c - k))]) (d := ![1 + c - k, e + (1 + c - k), 0]) (by
    intro i
    fin_cases i
    · left
      have j := mul_pos hK (add_pos (mul_pos H.hb G.hg) (mul_pos H.he hah))
      simp [rimSgn, ffp]; linarith
    · right
      constructor
      · simp [rimSgn, ffp]; exact le_of_eq (by ring)
      · simp [rimSgn, ffp]; linarith [mul_pos H.hh G.hg]
    · left
      have j := mul_pos G.hal H.x4F2
      simp [rimSgn, ffp]; linarith
    · left
      have j := mul_pos H.ha (neg_pos.2 h3)
      simp [rimSgn, ffp]; linarith
    · right
      constructor
      · have j := mul_nonneg H.he.le (sub_nonneg.2 G.h4)
        simp [rimSgn, ffp]; linarith
      · have j := mul_pos H.hk (add_pos H.he G.hg)
        simp [rimSgn, ffp]; linarith
    · left
      simp [rimSgn, ffp]; linarith [mul_pos H.hh G.hg]
    · right
      constructor
      · simp [rimSgn, ffp]; exact le_of_eq (by ring)
      · have j := mul_pos G.hg G.hg
        simp [rimSgn, ffp]; linarith
    · left
      have j := mul_pos hah H.x2F7
      simp [rimSgn, ffp]; linarith
    · right
      constructor
      · have j := G.h8
        simp [rimSgn, ffp]; linarith
      · have j1 := mul_pos ht0 G.hg
        have j2 := mul_pos H.hs (add_pos H.he G.hg)
        simp [rimSgn, ffp]; linarith)
  have r0 := key 0
  have r1 := key 1
  have r2 := key 2
  simp only [rimPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hY] at r0 r1 r2
  refine ⟨?_, ?_, r2⟩
  · rw [← neg_sub (x 1) (x 4), inner_neg_left]; linarith
  · rw [← neg_sub (x 1) (x 5), inner_neg_left]; linarith

/-- The rim 1235 at `C = x5 - x6`. -/
theorem rowsC (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (hg : 0 < 1 + c - k)
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (h2 : 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h))) :
    0 ≤ ⟪x 2 - x 1, x 5 - x 6⟫ ∧ 0 ≤ ⟪x 2 - x 3, x 5 - x 6⟫ := by
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have ht0 := sub_pos.2 ht1
  have hY : Y N s (-(1 - t)) 0 = x 5 - x 6 := by
    simp only [Y]; rw [L.hs, L.ht, N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have key := row_gen N hN ha2 hb0 L 1 (v := ![s, -(1 - t), 0]) (d := ![(s + 1) * (s - 1), (s + 1) * t, -(s + t - 1)]) (by
    intro i
    fin_cases i
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith [mul_pos H.hs H.hh]
    · left; simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith [H.x0F8]
    · left; simp [rimSgn, ffp]; linarith [mul_pos ht0 H.hk]
    · right
      constructor
      · simp [rimSgn, ffp]
      · simp [rimSgn, ffp]; linarith
    · left; simp [rimSgn, ffp]; linarith [mul_pos H.hs H.he, mul_pos ht0 hg]
    · left; simp [rimSgn, ffp]; linarith
    · right
      constructor
      · simp [rimSgn, ffp]; exact le_of_eq (by ring)
      · simp [rimSgn, ffp]; linarith)
  have r0 := key 0
  have r1 := key 1
  simp only [rimPair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hY] at r0 r1
  exact ⟨r0, r1⟩

/-- `S (x0 - x1)` in the corner frame. -/
private theorem frame0 (N : NF29 x) (L : Lt N a b h c e k s t) : (s + t - 1) • (x 0 - x 1) =
    ((s + t - 1) * h) • (x 3 - x 6) - (s * (b + h) - (1 - t) * a) • (x 4 - x 6) + (t * (a - h) + (s - 1) * b) • (x 5 - x 6) := by
  rw [L.ha, L.hb, L.hh, L.hs, L.ht, N.x0, N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module

/-- `S (x2 - x1)` in the corner frame. -/
private theorem frame2 (N : NF29 x) (L : Lt N a b h c e k s t) : (s + t - 1) • (x 2 - x 1) =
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

/-- `h g S (x2 - x1)` at `T`. -/
theorem frameT2 (N : NF29 x) (L : Lt N a b h c e k s t) : ((s + t - 1) * (h * (1 + c - k))) • (x 2 - x 1) =
    ((s + t - 1) * k) • TT x a h c e k - ((1 - t) * (1 + c - k) * (k * a - h * c) + s * e * (k * a - h * (1 + c))) • (x 4 - x 6) -
      (t * (1 + c - k) * (k * a - h * c) - (s - 1) * e * (k * a - h * (1 + c))) • (x 5 - x 6) := by
  unfold TT
  rw [L.ha, L.hh, L.hc, L.he, L.hk, L.hs, L.ht, N.x1, N.x2, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module

/-- `h g S T` in the corner frame. -/
theorem frameT (N : NF29 x) (L : Lt N a b h c e k s t) : (s + t - 1) • TT x a h c e k =
    ((s + t - 1) * (h * (1 + c - k))) • (x 3 - x 6) + ((1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k))) • (x 4 - x 6) +
      ((a - h) * (t * (1 + c - k) - (s - 1) * e)) • (x 5 - x 6) := by
  unfold TT
  rw [L.ha, L.hh, L.hc, L.he, L.hk, L.hs, L.ht, N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module

/-- `h g T` on the line through `P = x3 - x4` and `x2 - x3`. -/
theorem TT_eq (N : NF29 x) (L : Lt N a b h c e k s t) : TT x a h c e k = (h * c + a * (1 - k)) • (x 3 - x 4) + (a - h) • (x 2 - x 3) := by
  unfold TT
  rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module

/-- The exchange at `P = x3 - x4`, the branch `⟪C, P⟫ < 0`. -/
theorem exchP (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (L : Lt N a b h c e k s t) (G : GuardT a b h c e k s t)
    (hc : ⟪x 5 - x 6, x 3 - x 4⟫ < 0) : ⟪x 2 - x 1, x 3 - x 4⟫ ≤ ⟪x 0 - x 1, x 3 - x 4⟫ := by
  have E := (Exchange.exchange N hN hOB (by linarith [L.ha, L.hh, G.hah])
    (by have := G.hHM; rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk] at this; linarith)).2.1 hc
  rw [inner_sub_left (x 2), inner_sub_left (x 0)]; linarith

/-- `⟪B, P⟫ < 0 < ⟪U, P⟫`. -/
theorem signsP (N : NF29 x) (hOB : OB6 x) : ⟪x 4 - x 6, x 3 - x 4⟫ < 0 ∧ 0 < ⟪x 3 - x 6, x 3 - x 4⟫ := by
  have hbb : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have huu : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have eP : x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) := by module
  exact ⟨by rw [eP, inner_sub_right, real_inner_comm]; linarith [hOB.1], by rw [eP, inner_sub_right]; linarith [hOB.1]⟩

/-- **`⟪Q, P⟫ > 0`**, from the rims at `T` and the exchange. -/
theorem qP_pos (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (G : GuardT a b h c e k s t) (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (h34 : 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫) : 0 < ⟪QQ x h k, x 3 - x 4⟫ := by
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hs1 := sub_pos.2 G.hs
  obtain ⟨hbp, -⟩ := signsP N hOB
  by_contra hq
  push Not at hq
  have fQ := congrArg (fun y => ⟪y, x 3 - x 4⟫) (frameQ N L)
  simp only [inner_sub_left (_ • _) (_ • _), real_inner_smul_left] at fQ
  have hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e) :=
    add_pos (mul_pos H.ht H.x0F4) (mul_pos hs1 (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)))
  have hc : ⟪x 5 - x 6, x 3 - x 4⟫ < 0 := by
    have j : (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) * ⟪x 5 - x 6, x 3 - x 4⟫ < 0 := by
      linarith [mul_nonneg hsg.le (neg_nonneg.2 hq), mul_pos hL (neg_pos.2 hbp)]
    exact neg_of_mul_neg_right j hNn.le
  have hy := exchP N hN hOB L G hc
  have h4 := sub_nonneg.2 G.h4
  have hF : 0 < (1 - t) * (1 + c - k) * (k * a - h * c) + s * e * (k * a - h * (1 + c)) :=
    add_pos_of_pos_of_nonneg (mul_pos (mul_pos (sub_pos.2 G.ht1) G.hg) H.x0F4) (mul_nonneg (mul_pos H.hs H.he).le h4)
  have hG : 0 < t * (1 + c - k) * (k * a - h * c) - (s - 1) * e * (k * a - h * (1 + c)) := by
    linarith [mul_pos H.x0F4 H.x2F7, mul_pos (mul_pos hs1 H.he) H.hh]
  have f2 := congrArg (fun y => ⟪y, x 3 - x 4⟫) (frameT2 N L)
  simp only [inner_sub_left (_ • _ - _ • _) (_ • _), inner_sub_left (_ • _) (_ • _), real_inner_smul_left] at f2
  rw [real_inner_comm (x 3 - x 4) (TT x a h c e k)] at f2
  have hSg := mul_pos hsg (mul_pos H.hh G.hg)
  have h2 : 0 < ⟪x 2 - x 1, x 3 - x 4⟫ := by
    refine pos_of_mul_pos_right (a := (s + t - 1) * (h * (1 + c - k))) ?_ hSg.le
    linarith [mul_nonneg (mul_pos hsg H.hk).le h34, mul_pos hF (neg_pos.2 hbp), mul_pos hG (neg_pos.2 hc)]
  unfold QQ at hq
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left] at hq
  linarith [mul_pos (sub_pos.2 G.hhk) h2, mul_nonneg H.hk.le (sub_nonneg.2 hy)]

/-- The last step of the transport. -/
theorem below (N : NF29 x) (L : Lt N a b h c e k s t) (G : GuardT a b h c e k s t) (hqP : 0 < ⟪QQ x h k, x 3 - x 4⟫)
    (hqT : ⟪QQ x h k, TT x a h c e k⟫ ≤ 0) : ⟪x 2 - x 3, QQ x h k⟫ < 0 := by
  rw [TT_eq N L, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hqT
  have j : 0 < (a - h) * -⟪QQ x h k, x 2 - x 3⟫ := by linarith [mul_pos G.hal hqP]
  rw [real_inner_comm]
  linarith [pos_of_mul_pos_right j (sub_pos.2 G.hah).le]

/-- `⟪Q, T⟫ ≤ 0` from the rim 0143. -/
theorem qT_of (N : NF29 x) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (G : GuardT a b h c e k s t)
    (h0 : ⟪x 0 - x 1, TT x a h c e k⟫ ≤ 0) (h4 : ⟪x 4 - x 1, TT x a h c e k⟫ ≤ 0) (h34 : 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫) :
    ⟪QQ x h k, TT x a h c e k⟫ ≤ 0 := by
  have hah := sub_pos.2 G.hah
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
    linarith [mul_nonneg H.hk.le h34, mul_nonneg (sub_nonneg.2 G.hck) (neg_nonneg.2 h4), mul_nonneg H.he.le (neg_nonneg.2 h5)]
  linarith [mul_nonneg H.hk.le (neg_nonneg.2 h0), mul_nonneg H.hh.le h2]

/-- The rim 12365 at a view in the plane of the facet 1456: `x6 < x5`, and `x2 < x3 < x6` or `x3 < x2 < x1`. -/
private theorem rim12365 (N : NF29 x) {q : ℝ³} (f0 : 0 < ⟪(s0x_fac29 N.facets).N 0, q⟫) (f1 : 0 < ⟪(s0x_fac29 N.facets).N 1, q⟫)
    (f2 : 0 < ⟪(s0x_fac29 N.facets).N 2, q⟫) (f3 : 0 < ⟪(s0x_fac29 N.facets).N 3, q⟫) (f4 : ⟪(s0x_fac29 N.facets).N 4, q⟫ < 0)
    (f5 : ⟪(s0x_fac29 N.facets).N 5, q⟫ = 0) (f6 : ⟪(s0x_fac29 N.facets).N 6, q⟫ < 0) (f7 : ⟪(s0x_fac29 N.facets).N 7, q⟫ < 0)
    (f8 : 0 < ⟪(s0x_fac29 N.facets).N 8, q⟫) (z65 : ⟪x 6, q⟫ < ⟪x 5, q⟫)
    (hz : ⟪x 2, q⟫ < ⟪x 3, q⟫ ∧ ⟪x 3, q⟫ < ⟪x 6, q⟫ ∨ ⟪x 3, q⟫ < ⟪x 2, q⟫ ∧ ⟪x 2, q⟫ < ⟪x 1, q⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![1, 2, 3, 6, 5] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![1, 2, 3, 6, 5] : Fin 5 → Fin 7) := by decide
        exact h) (U := {0, 1, 2, 3, 8}) (Dn := {4, 5, 6, 7})
    (by unfold S0xCycUD; decide) q (x 3 - x 1) 0
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl f0
        | exact Or.inl f1
        | exact Or.inl f2
        | exact Or.inl f3
        | exact Or.inl f8)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl (neg_pos.2 f4)
        | exact Or.inl (neg_pos.2 f6)
        | exact Or.inl (neg_pos.2 f7)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact f5, Or.inl (neg_pos.2 (edge_neg F _ (by decide) (by decide)))⟩)
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have m1 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m1
      have m2 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m2
      have m3 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m3
      have m4 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m4
      simp at m1 m2 m3 m4
      rcases hz with ⟨z, z'⟩ | ⟨z, z'⟩ <;> linarith

/-- The rim 12364 at a view in the plane of the facet 1456: `x4 < x6`, and `x1 < x2 < x3` or `x6 < x3 < x2`. -/
private theorem rim12364 (N : NF29 x) {q : ℝ³} (f0 : 0 < ⟪(s0x_fac29 N.facets).N 0, q⟫) (f1 : 0 < ⟪(s0x_fac29 N.facets).N 1, q⟫)
    (f2 : 0 < ⟪(s0x_fac29 N.facets).N 2, q⟫) (f3 : 0 < ⟪(s0x_fac29 N.facets).N 3, q⟫) (f4 : ⟪(s0x_fac29 N.facets).N 4, q⟫ < 0)
    (f5 : ⟪(s0x_fac29 N.facets).N 5, q⟫ = 0) (f6 : ⟪(s0x_fac29 N.facets).N 6, q⟫ < 0) (f7 : ⟪(s0x_fac29 N.facets).N 7, q⟫ < 0)
    (f8 : 0 < ⟪(s0x_fac29 N.facets).N 8, q⟫) (z46 : ⟪x 4, q⟫ < ⟪x 6, q⟫)
    (hz : ⟪x 1, q⟫ < ⟪x 2, q⟫ ∧ ⟪x 2, q⟫ < ⟪x 3, q⟫ ∨ ⟪x 3, q⟫ < ⟪x 2, q⟫ ∧ ⟪x 6, q⟫ < ⟪x 3, q⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![1, 2, 3, 6, 4] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![1, 2, 3, 6, 4] : Fin 5 → Fin 7) := by decide
        exact h) (U := {0, 1, 2, 3, 5, 8}) (Dn := {4, 6, 7})
    (by unfold S0xCycUD; decide) q (x 1 - x 3) 0
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl f0
        | exact Or.inl f1
        | exact Or.inl f2
        | exact Or.inl f3
        | exact Or.inl f8
        | exact Or.inr ⟨f5, Or.inl (edge_pos F _ (by decide) (by decide))⟩)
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
      have m1 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m1
      have m2 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m2
      have m3 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m3
      have m4 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m4
      simp at m1 m2 m3 m4
      rcases hz with ⟨z, z'⟩ | ⟨z, z'⟩ <;> linarith

/-- `Transport.rim02365` with the facing of facet 2 allowed to vanish at `q` if it is
    positive at `x 3 - x 1`. -/
private theorem rim02365L (N : NF29 x) {q : ℝ³} (f0 : ⟪(s0x_fac29 N.facets).N 0, q⟫ < 0) (f1 : ⟪(s0x_fac29 N.facets).N 1, q⟫ = 0)
    (f2 : 0 < ⟪(s0x_fac29 N.facets).N 2, q⟫ ∨ (⟪(s0x_fac29 N.facets).N 2, q⟫ = 0 ∧ 0 < ⟪(s0x_fac29 N.facets).N 2, x 3 - x 1⟫)) (f3 : 0 < ⟪(s0x_fac29 N.facets).N 3, q⟫) (f4 : ⟪(s0x_fac29 N.facets).N 4, q⟫ < 0)
    (f5 : ⟪(s0x_fac29 N.facets).N 5, q⟫ = 0) (f6 : ⟪(s0x_fac29 N.facets).N 6, q⟫ < 0) (f7 : ⟪(s0x_fac29 N.facets).N 7, q⟫ < 0)
    (f8 : 0 < ⟪(s0x_fac29 N.facets).N 8, q⟫) (z65 : ⟪x 6, q⟫ < ⟪x 5, q⟫)
    (z23 : ⟪x 2, q⟫ < ⟪x 3, q⟫) (z36 : ⟪x 3, q⟫ < ⟪x 6, q⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr5, hc⟩ := exists_sep F hn (k := 5) (by norm_num)
    (c := (![0, 2, 3, 6, 5] : ZMod 5 → Fin 7))
    (by have h : Function.Injective (![0, 2, 3, 6, 5] : Fin 5 → Fin 7) := by decide
        exact h) (U := {2, 3, 8}) (Dn := {0, 1, 4, 5, 6, 7})
    (by unfold S0xCycUD; decide) q (x 3 - x 1) 0
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | (rcases f2 with h2 | ⟨h2, h2'⟩
           · exact Or.inl h2
           · exact Or.inr ⟨h2, Or.inl h2'⟩)
        | exact Or.inl f3
        | exact Or.inl f8)
    (by
      intro t ht
      fin_cases t <;> first
        | exact absurd ht (by decide)
        | exact Or.inl (neg_pos.2 f0)
        | exact Or.inl (neg_pos.2 f4)
        | exact Or.inl (neg_pos.2 f6)
        | exact Or.inl (neg_pos.2 f7)
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact f1, Or.inl (neg_pos.2 (edge_neg F _ (by decide) (by decide)))⟩
        | exact Or.inr ⟨by rw [neg_eq_zero]; exact f5, Or.inl (neg_pos.2 (edge_neg F _ (by decide) (by decide)))⟩)
  have hcase : (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3) ∨ (i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 4) ∨
      (i = 0 ∧ j = 1 ∧ l = 3 ∧ r = 4) ∨ (i = 0 ∧ j = 2 ∧ l = 3 ∧ r = 4) ∨
      (i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4) := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
  · rcases hc with hc | hc <;>
    · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
      have m1 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m1
      have m2 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m2
      have m3 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m3
      have m4 : ⟪x _, q⟫ ≤ ⟪x _, q⟫ := key_base m4
      simp at m1 m2 m3 m4
      linarith only [z36, m4, z23, m3, z65]

/-- `Q` in the edges at `x1` of the facet 1456. -/
theorem QQ_eq (N : NF29 x) (L : Lt N a b h c e k s t) :
    QQ x h k = (k * a - h * c) • (x 1 - x 4) + (k * b + h * e) • (x 5 - x 1) := by
  unfold QQ
  rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk, N.x0, N.x1, N.x2, N.x4, N.x5]; simp only [nfP]; module

/-- The view `W = C - l B` in the base plane. -/
noncomputable def WW (x : Fin 7 → ℝ³) (l : ℝ) : ℝ³ := (x 5 - x 6) - l • (x 4 - x 6)

private theorem WW_eq (N : NF29 x) (L : Lt N a b h c e k s t) (l : ℝ) :
    WW x l = (s - l * (s - 1)) • (x 1 - x 4) + (1 - t + l * t) • (x 5 - x 1) := by
  unfold WW; rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module

/-- **The two pentagons at `W = C - l B`**, `0 < l < L / N`: what their failure says about `x2 - x3`, `U` and `x2 - x1`. -/
theorem moving (N : NF29 x) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) (hOB : OB6 x) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e)) (ht1 : t < 1) (hg : 0 < 1 + c - k) (hhk : h < k) {l : ℝ} (hl : 0 < l)
    (hl1 : l * (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (h2 : 0 < (s - l * (s - 1)) * (b * (1 - k) + e * (1 - h)) - (1 - t + l * t) * (a * (1 - k) - c * (1 - h))) :
    (0 < ⟪x 2 - x 3, WW x l⟫ → ⟪x 3 - x 6, WW x l⟫ ≤ 0 ∧ 0 ≤ ⟪x 2 - x 1, WW x l⟫) ∧
    (⟪x 2 - x 3, WW x l⟫ < 0 → 0 ≤ ⟪x 3 - x 6, WW x l⟫ ∧ ⟪x 2 - x 1, WW x l⟫ ≤ 0) := by
  have hD := stageG_D2pos N
  have hK := H.x0F4
  have hJ : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have ht0 := sub_pos.2 ht1
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hbb : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hcc : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hβ : ⟪x 4 - x 6, WW x l⟫ < 0 := by
    unfold WW; rw [inner_sub_right, real_inner_smul_right]; linarith [mul_pos hl hbb, hOB.2.2]
  have hγ : 0 < ⟪x 5 - x 6, WW x l⟫ := by
    unfold WW; rw [inner_sub_right, real_inner_smul_right, real_inner_comm (x 4 - x 6) (x 5 - x 6)]
    linarith [mul_nonneg hl.le (neg_nonneg.2 hOB.2.2)]
  have hσ : 0 < 1 - t + l * t := add_pos ht0 (mul_pos hl H.ht)
  have hρ : 0 < s - l * (s - 1) := by
    refine pos_of_mul_pos_right (a := k * b + h * e) ?_ hJ.le
    linarith [mul_pos hl (mul_pos H.ht hK), mul_pos ht0 hK]
  have hLp : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c) :=
    (mul_pos hl hNn).trans hl1
  have hFQ : 0 < (k * a - h * c) * (1 - b - h) + (k * b + h * e) * a := by linarith [mul_pos H.hh H.x2F3, mul_pos (sub_pos.2 hhk) H.ha]
  have hF3 : 0 < (s - l * (s - 1)) * (1 - b - h) + (1 - t + l * t) * a := by
    refine pos_of_mul_pos_right (a := s * (k * b + h * e) - (1 - t) * (k * a - h * c)) ?_ hLp.le
    linarith [mul_pos (sub_pos.2 hl1) H.x0F8, mul_pos hl (mul_pos hsg hFQ)]
  have e0 : ∀ i, ⟪(s0x_fac29 N.facets).N i, WW x l⟫ =
      (s - l * (s - 1)) * ⟪(s0x_fac29 N.facets).N i, x 1 - x 4⟫ + (1 - t + l * t) * ⟪(s0x_fac29 N.facets).N i, x 5 - x 1⟫ := by
    intro i; rw [WW_eq N L, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have E := L.ha; have E1 := L.hb; have E2 := L.hh; have E3 := L.hc; have E4 := L.he; have E5 := L.hk; have E6 := L.hs; have E7 := L.ht
  have f0 : 0 < ⟪(s0x_fac29 N.facets).N 0, WW x l⟫ := by
    rw [e0, facing_eq, facing_eq, slk_012, slk_012, slk_012]
    refine lt_of_lt_of_eq (mul_pos hD (sub_pos.2 hl1)) ?_
    simp; rw [E, E1, E2, E3, E4, E5]; ring
  have f1 : 0 < ⟪(s0x_fac29 N.facets).N 1, WW x l⟫ := by
    rw [e0, facing_eq, facing_eq, slk_015, slk_015, slk_015]
    refine lt_of_lt_of_eq (mul_pos hD (mul_pos H.hh hρ)) ?_
    simp; rw [E2]; ring
  have f2 : 0 < ⟪(s0x_fac29 N.facets).N 2, WW x l⟫ := by
    rw [e0, facing_eq, facing_eq, slk_023, slk_023, slk_023]
    refine lt_of_lt_of_eq (mul_pos hD h2) ?_
    simp; rw [E, E1, E2, E3, E4, E5]; ring
  have f3 : 0 < ⟪(s0x_fac29 N.facets).N 3, WW x l⟫ := by
    rw [e0, facing_eq, facing_eq, slk_035, slk_035, slk_035]
    refine lt_of_lt_of_eq (mul_pos hD hF3) ?_
    simp; rw [E, E1, E2]; ring
  have f4 : ⟪(s0x_fac29 N.facets).N 4, WW x l⟫ < 0 := by
    rw [e0, facing_eq, facing_eq, slk_124, slk_124, slk_124]
    refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos hD (mul_pos H.hk hσ)))
    simp; rw [E5]; ring
  have f5 : ⟪(s0x_fac29 N.facets).N 5, WW x l⟫ = 0 := by
    rw [e0, facing_eq, facing_eq, slk_1456, slk_1456, slk_1456]; simp
  have f6 : ⟪(s0x_fac29 N.facets).N 6, WW x l⟫ < 0 := by
    rw [e0, facing_eq, facing_eq, slk_234, slk_234, slk_234]
    refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos hD (add_pos (mul_pos hρ H.he) (mul_pos hσ hg))))
    simp; rw [E3, E4, E5]; ring
  have f7 : ⟪(s0x_fac29 N.facets).N 7, WW x l⟫ < 0 := by
    rw [e0, facing_eq, facing_eq, slk_346, slk_346, slk_346]
    refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos hD hsg))
    simp; rw [E6, E7]; ring
  have f8 : 0 < ⟪(s0x_fac29 N.facets).N 8, WW x l⟫ := by
    rw [e0, facing_eq, facing_eq, slk_356, slk_356, slk_356]
    refine lt_of_lt_of_eq (mul_pos hD (mul_pos hl hsg)) ?_
    simp; rw [E6, E7]; ring
  simp only [inner_sub_left (x _) (x _) (WW x l)] at hβ hγ ⊢
  refine ⟨fun hd => ⟨?_, ?_⟩, fun hd => ⟨?_, ?_⟩⟩
  · by_contra hu
    exact hn (rim12364 N f0 f1 f2 f3 f4 f5 f6 f7 f8 (by linarith) (Or.inr ⟨by linarith, by linarith⟩))
  · by_contra hu
    exact hn (rim12365 N f0 f1 f2 f3 f4 f5 f6 f7 f8 (by linarith) (Or.inr ⟨by linarith, by linarith⟩))
  · by_contra hu
    exact hn (rim12365 N f0 f1 f2 f3 f4 f5 f6 f7 f8 (by linarith) (Or.inl ⟨by linarith, by linarith⟩))
  · by_contra hu
    exact hn (rim12364 N f0 f1 f2 f3 f4 f5 f6 f7 f8 (by linarith) (Or.inl ⟨by linarith, by linarith⟩))

/-- **The endgame**: `x2` is below `x3` at `Q`; the pentagons on the segment from `C` to `Q` close the shape. -/
theorem endgame (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e))
    (ht1 : t < 1) (hg : 0 < 1 + c - k) (hhk : h < k)
    (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c)) (h23 : ⟪x 2 - x 3, QQ x h k⟫ < 0)
    (hii : (0 ≤ s * k - (1 - t) * c - s * e ∧ 0 ≤ t * (c - k) - (s - 1) * e ∧ 0 < (s * k - (1 - t) * c - s * e) + (t * (c - k) - (s - 1) * e)) ∨
      (t * c ≠ s * e ∧ 0 < s * (b * (1 - k) + e * (1 - h)) - (1 - t) * (a * (1 - k) - c * (1 - h)))) : False := by
  have hn : ¬ LexAny29 (s0x_fac29 N.facets) := fun hX => hN.2 (Minimality.Gen.lexAny_hasInwardMotion (s0x_fac29 N.facets) N.inj hX)
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hK := H.x0F4
  have hJ : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have hbb : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hcc : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  obtain ⟨lam, hlam⟩ : ∃ l, l = (s * (k * b + h * e) - (1 - t) * (k * a - h * c)) / (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) := ⟨_, rfl⟩
  have hl0 : 0 < lam := by rw [hlam]; exact div_pos hL hNn
  have hlN : lam * (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) = s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by
    rw [hlam]; exact div_mul_cancel₀ _ hNn.ne'
  have af : ∀ (y : ℝ³) (l : ℝ), ⟪y, WW x l⟫ = ⟪y, x 5 - x 6⟫ - l * ⟪y, x 4 - x 6⟫ := by
    intro y l; unfold WW; rw [inner_sub_right, real_inner_smul_right]
  have hQW : (s + t - 1) • QQ x h k = (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) • WW x lam := by
    have e1 : k * (s * (b + h) - (1 - t) * a) - h * (s * k - (1 - t) * c - s * e) =
        lam * (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) := by rw [hlN]; ring
    rw [frameQ N L, e1]; unfold WW; module
  have hDl : ⟪x 2 - x 3, WW x lam⟫ < 0 := by
    have f := congrArg (fun y => ⟪x 2 - x 3, y⟫) hQW
    simp only [real_inner_smul_right] at f
    refine neg_of_mul_neg_right (a := t * (k * a - h * c) + (s - 1) * (k * b + h * e)) ?_ hNn.le
    rw [← f]; exact mul_neg_of_pos_of_neg hsg h23
  have hFl : 0 < (s - lam * (s - 1)) * (b * (1 - k) + e * (1 - h)) - (1 - t + lam * t) * (a * (1 - k) - c * (1 - h)) := by
    refine pos_of_mul_pos_right (a := t * (k * a - h * c) + (s - 1) * (k * b + h * e)) ?_ hNn.le
    have j := mul_pos hsg (mul_pos (sub_pos.2 hhk) (add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)))
    refine lt_of_lt_of_eq j ?_
    linear_combination ((s - 1) * (b * (1 - k) + e * (1 - h)) + t * (a * (1 - k) - c * (1 - h))) * hlN
  have hin : ∀ l, l < lam → l * (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) < s * (k * b + h * e) - (1 - t) * (k * a - h * c) := by
    intro l hl; rw [← hlN]; exact mul_lt_mul_of_pos_right hl hNn
  rcases hii with ⟨hbe, hva, hbv⟩ | ⟨hne, hF0⟩
  · -- near `Q`
    obtain ⟨τ, h0, h1, e1, e2⟩ := aff_near (B := lam * ⟪x 2 - x 3, x 4 - x 6⟫)
      (D := lam * ((-(s - 1)) * (b * (1 - k) + e * (1 - h)) - t * (a * (1 - k) - c * (1 - h)))) hDl (neg_neg_of_pos hFl)
    have hl : 0 < (1 - τ) * lam := mul_pos (by linarith) hl0
    have hl' : (1 - τ) * lam < lam := by linarith [mul_pos h0 hl0]
    obtain ⟨-, m⟩ := moving N hn hOB L H hNn ht1 hg hhk hl (hin _ hl') (by linarith)
    rw [af] at e1
    obtain ⟨u0, u1⟩ := m (by rw [af]; linarith)
    have f := congrArg (fun y => ⟪y, WW x ((1 - τ) * lam)⟫) (frame2 N L)
    simp only [inner_add_left, inner_sub_left (_ • _) (_ • _), real_inner_smul_left] at f
    have hβ : ⟪x 4 - x 6, WW x ((1 - τ) * lam)⟫ < 0 := by
      rw [af]; linarith [mul_pos hl hbb, hOB.2.2]
    have hγ : 0 < ⟪x 5 - x 6, WW x ((1 - τ) * lam)⟫ := by
      rw [af, real_inner_comm (x 4 - x 6) (x 5 - x 6)]; linarith [mul_nonneg hl.le (neg_nonneg.2 hOB.2.2)]
    have j1 := mul_nonneg (mul_pos hsg H.hk).le u0
    have j2 := mul_nonneg hbe (neg_pos.2 hβ).le
    have j3 := mul_nonneg hva hγ.le
    have j4 := mul_nonneg hsg.le (neg_nonneg.2 u1)
    rcases hbe.lt_or_eq with hb | hb
    · linarith [mul_pos hb (neg_pos.2 hβ)]
    · have hv : 0 < t * (c - k) - (s - 1) * e := by linarith
      linarith [mul_pos hv hγ]
  · obtain ⟨c21, c23⟩ := rowsC N hN ha2 hb0 L H ht1 hg hL hF0
    have hF : ∀ l, 0 < l → l < lam →
        0 < (s - l * (s - 1)) * (b * (1 - k) + e * (1 - h)) - (1 - t + l * t) * (a * (1 - k) - c * (1 - h)) := by
      intro l h0 h1
      refine pos_of_mul_pos_right (a := lam) ?_ hl0.le
      linarith [mul_pos (sub_pos.2 h1) hF0, mul_pos h0 hFl]
    have mv := fun l h0 h1 => moving N hn hOB L H hNn ht1 hg hhk h0 (hin l h1) (hF l h0 h1)
    rw [af] at hDl
    have hD1 : 0 < ⟪x 2 - x 3, x 4 - x 6⟫ := pos_of_mul_pos_right (a := lam) (by linarith) hl0.le
    obtain ⟨l, hl⟩ : ∃ l, l = ⟪x 2 - x 3, x 5 - x 6⟫ / ⟪x 2 - x 3, x 4 - x 6⟫ := ⟨_, rfl⟩
    have hlD : l * ⟪x 2 - x 3, x 4 - x 6⟫ = ⟪x 2 - x 3, x 5 - x 6⟫ := by rw [hl]; exact div_mul_cancel₀ _ hD1.ne'
    have hlnn : 0 ≤ l := by rw [hl]; exact div_nonneg c23 hD1.le
    have hll : l < lam := lt_of_mul_lt_mul_right (by linarith) hD1.le
    have right : ∀ y : ℝ³, (∀ l', l < l' → l' < lam → 0 ≤ ⟪y, WW x l'⟫) → 0 ≤ ⟪y, WW x l⟫ := by
      intro y hy
      by_contra hc
      push Not at hc
      obtain ⟨τ, h0, h1, e1, -⟩ := aff_near (B := -((lam - l) * ⟪y, x 4 - x 6⟫)) (D := 0) hc (by norm_num : (-1 : ℝ) < 0)
      have p := mul_pos h0 (sub_pos.2 hll)
      have p' := mul_pos (sub_pos.2 h1) (sub_pos.2 hll)
      have := hy (l + τ * (lam - l)) (by linarith) (by linarith)
      rw [af] at this e1
      linarith
    have left : 0 < l → ∀ y : ℝ³, (∀ l', 0 < l' → l' < l → 0 ≤ ⟪y, WW x l'⟫) → 0 ≤ ⟪y, WW x l⟫ := by
      intro hlp y hy
      by_contra hc
      push Not at hc
      obtain ⟨τ, h0, h1, e1, -⟩ := aff_near (B := l * ⟪y, x 4 - x 6⟫) (D := 0) hc (by norm_num : (-1 : ℝ) < 0)
      have p := mul_pos h0 hlp
      have p' := mul_pos (sub_pos.2 h1) hlp
      have := hy (l - τ * l) (by linarith) (by linarith)
      rw [af] at this e1
      linarith
    have neg1 : ∀ l', l < l' → ⟪x 2 - x 3, WW x l'⟫ < 0 := fun l' h => by
      rw [af]; linarith [mul_pos (sub_pos.2 h) hD1]
    have pos1 : ∀ l', l' < l → 0 < ⟪x 2 - x 3, WW x l'⟫ := fun l' h => by
      rw [af]; linarith [mul_pos (sub_pos.2 h) hD1]
    have hD0 : ⟪x 2 - x 3, WW x l⟫ = 0 := by rw [af]; linarith
    have u1 := right (x 3 - x 6) fun l' h h' => ((mv l' (lt_of_le_of_lt hlnn h) h').2 (neg1 l' h)).1
    have v1 := right (x 1 - x 2) fun l' h h' => by
      have := ((mv l' (lt_of_le_of_lt hlnn h) h').2 (neg1 l' h)).2
      rw [← neg_sub (x 2) (x 1), inner_neg_left]; linarith
    have u2 : 0 ≤ ⟪x 6 - x 3, WW x l⟫ := by
      rcases hlnn.lt_or_eq with hp | hp
      · refine left hp _ fun l' h h' => ?_
        have := ((mv l' h (h'.trans hll)).1 (pos1 l' h')).1
        rw [← neg_sub (x 3) (x 6), inner_neg_left]; linarith
      · rw [af, ← hp, ← neg_sub (x 3) (x 6), inner_neg_left]; linarith [hOB.2.1]
    have v2 : 0 ≤ ⟪x 2 - x 1, WW x l⟫ := by
      rcases hlnn.lt_or_eq with hp | hp
      · exact left hp _ fun l' h h' => ((mv l' h (h'.trans hll)).1 (pos1 l' h')).2
      · rw [af, ← hp]; linarith
    have hγ : 0 < ⟪x 5 - x 6, WW x l⟫ := by
      rw [af, real_inner_comm (x 4 - x 6) (x 5 - x 6)]; linarith [mul_nonneg hlnn (neg_nonneg.2 hOB.2.2)]
    have r6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by
      rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
    have r2 : x 2 - x 1 = k • (x 3 - x 1) - c • (x 4 - x 1) - e • (x 5 - x 1) := by
      rw [L.hc, L.he, L.hk, N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP]; module
    have g6 := congrArg (fun y => ⟪y, WW x l⟫) r6
    have g2 := congrArg (fun y => ⟪y, WW x l⟫) r2
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at g6 g2 hD0 u1 v1 u2 v2 hγ
    set z1 := ⟪x 1, WW x l⟫
    set z2 := ⟪x 2, WW x l⟫
    set z3 := ⟪x 3, WW x l⟫
    set z4 := ⟪x 4, WW x l⟫
    set z5 := ⟪x 5, WW x l⟫
    set z6 := ⟪x 6, WW x l⟫
    have q3 : z3 - z1 = 0 := by linarith
    have q6 : z6 - z1 = 0 := by linarith
    have q2 : z2 - z1 = 0 := by linarith
    have j : (t * c - s * e) * (z5 - z1) = 0 := by linear_combination (-c) * g6 - s * g2 + c * q6 + s * q2 - s * k * q3
    have q5 := (mul_eq_zero.1 j).resolve_left (sub_ne_zero.2 hne)
    linarith

set_option linter.unusedVariables false in
/-- The scalar end of `belowB`, over the inner products. -/
private theorem belowB_scalar (H : Cvx a b h c e k s t) (G : GuardT a b h c e k s t) (R : GuardB a b h c e k s t)
    {UB UC BC BB bP cP uP V Y BT CT QP QT TP W M0 M2 : ℝ}
    (h5 : Y ≤ 0) (h34 : 0 ≤ TP) (hbp : bP < 0) (hUY : 0 ≤ V) (hd : 0 ≤ W)
    (fQ : (s + t - 1) * QP =
      (k * (t * (a - h) + (s - 1) * b) - h * (t * (c - k) - (s - 1) * e)) * cP -
        (k * (s * (b + h) - (1 - t) * a) - h * (s * k - (1 - t) * c - s * e)) * bP)
    (f1 : (s + t - 1) * V = (s - 1) * UC - s * UB)
    (f2 : (s + t - 1) * BT = (s + t - 1) * (h * (1 + c - k)) * UB +
      ((1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k))) * BB +
      (a - h) * (t * (1 + c - k) - (s - 1) * e) * BC)
    (f3 : (s + t - 1) * Y = (s - 1) * CT - s * BT)
    (f4 : (s + t - 1) * QT =
      (k * (t * (a - h) + (s - 1) * b) - h * (t * (c - k) - (s - 1) * e)) * CT -
        (k * (s * (b + h) - (1 - t) * a) - h * (s * k - (1 - t) * c - s * e)) * BT)
    (f5 : (s + t - 1) * TP = (s + t - 1) * (h * (1 + c - k)) * uP +
      ((1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k))) * bP +
      (a - h) * (t * (1 + c - k) - (s - 1) * e) * cP)
    (f6 : QT = (h * c + a * (1 - k)) * QP + (a - h) * W)
    (pB : bP = UB - BB) (pC : cP = UC - BC)
    (ex : cP < 0 → M2 ≤ M0)
    (h0' : (s + t - 1) * M0 = (s + t - 1) * h * uP - (s * (b + h) - (1 - t) * a) * bP +
      (t * (a - h) + (s - 1) * b) * cP)
    (h2' : (s + t - 1) * M2 = (s + t - 1) * k * uP - (s * k - (1 - t) * c - s * e) * bP +
      (t * (c - k) - (s - 1) * e) * cP)
    (o1 : UB ≤ 0) (o3 : BC ≤ 0) : False := by
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hs1 := sub_pos.2 G.hs
  have hK := H.x0F4
  have hah := sub_pos.2 G.hah
  have hJ : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e) := add_pos (mul_pos H.ht hK) (mul_pos hs1 hJ)
  have hua := G.h8
  have hgg := mul_pos hsg (mul_pos H.hh G.hg)
  have hθ : 0 < (a - h) * (t * (1 + c - k) - (s - 1) * e) := mul_pos hah H.x2F7
  have hE0 := R.hE0
  have hER := R.hER
  have hG : 0 < t * (1 + c - k) * (k * a - h * c) - (s - 1) * e * (k * a - h * (1 + c)) := by
    linarith [mul_pos hK H.x2F7, mul_pos (mul_pos hs1 H.he) H.hh]
  have hm : 0 < h * ((1 + c - k) * b + e * (a - h)) := mul_pos H.hh (add_pos (mul_pos G.hg H.hb) (mul_pos H.he hah))
  have hg1 := G.hhk
  have hal := G.hal
  have hhg := mul_pos H.hh G.hg
  set ua := (1 - t) * (a * (1 + c - k)) + s * (e * (a - h) - h * (1 + c - k)) with hua'
  set gS := (s + t - 1) * (h * (1 + c - k)) with hgS
  set th := (a - h) * (t * (1 + c - k) - (s - 1) * e) with hth
  set al := h * c + a * (1 - k) with hal'
  set Nn := t * (k * a - h * c) + (s - 1) * (k * b + h * e) with hNn'
  set Ln := s * (k * b + h * e) - (1 - t) * (k * a - h * c) with hLn'
  set Fs := (1 - t) * (1 + c - k) * (k * a - h * c) + s * e * (k * a - h * (1 + c)) with hFs
  set Gs := t * (1 + c - k) * (k * a - h * c) - (s - 1) * e * (k * a - h * (1 + c)) with hGs
  set mm := h * ((1 + c - k) * b + e * (a - h)) with hmm
  set K := k * a - h * c with hK'
  have q1 : (s - 1) * QT ≤ K * BT := by
    have i1 : (s - 1) * CT ≤ s * BT := by linarith [mul_nonneg hsg.le (neg_nonneg.2 h5)]
    have i2 : (s + t - 1) * QT = Nn * CT - Ln * BT := by rw [f4, hNn', hLn', hK']; ring
    have i3 : s * Nn - (s - 1) * Ln = (s + t - 1) * K := by rw [hNn', hLn']; ring
    have i4 : 0 ≤ (s + t - 1) * (K * BT - (s - 1) * QT) := by
      have e1 : (s + t - 1) * (K * BT - (s - 1) * QT) = Nn * (s * BT - (s - 1) * CT) := by linear_combination (-(s - 1)) * i2 - BT * i3
      rw [e1]; exact mul_nonneg hNn.le (sub_nonneg.2 i1)
    linarith [nonneg_of_mul_nonneg_right i4 hsg]
  have q2 : al * QP ≤ QT := by rw [f6]; linarith [mul_nonneg hah.le hd]
  have q3 : (s + t - 1) * QP = -(Ln * bP) + Nn * cP := by rw [fQ, hNn', hLn', hK']; ring
  have q4 : (s + t - 1) * BT ≤ -(ua * bP) + (gS + ua) * UB := by
    rw [f2]; linarith [mul_nonneg hθ.le (neg_nonneg.2 o3), congrArg (fun z => ua * z) pB]
  have star : (s - 1) * al * (-(Ln * bP) + Nn * cP) ≤ K * (-(ua * bP) + (gS + ua) * UB) := by
    rw [← q3]
    have i1 := mul_le_mul_of_nonneg_left q2 (mul_pos hsg hs1).le
    have i2 := mul_le_mul_of_nonneg_left q1 hsg.le
    have i3 := mul_le_mul_of_nonneg_left q4 hK.le
    linarith
  have hbP := neg_pos.2 hbp
  have hguu : 0 < gS + ua := by linarith
  rcases le_or_gt 0 cP with hc | hc
  · linarith [mul_pos hE0 hbP, mul_nonneg (mul_pos (mul_pos hs1 hal) hNn).le hc, mul_nonneg (mul_pos hK hguu).le (neg_nonneg.2 o1)]
  · have hy := ex hc
    have hi : (s - 1) * -cP ≤ s * -UB := by
      linarith [mul_nonneg hsg.le hUY, mul_nonneg hs1.le (neg_nonneg.2 o3), congrArg (fun z => (s - 1) * z) pC]
    have bd : s * ((s - 1) * al * Ln - K * ua) * -bP + (s - 1) * (K * (gS + ua) - s * al * Nn) * -cP ≤ 0 := by
      linarith [mul_le_mul_of_nonneg_left star H.hs.le, mul_le_mul_of_nonneg_left hi (mul_pos hK hguu).le]
    have hR : ((s - 1) * mm + Gs) * -cP ≤ (s * mm - Fs) * -bP := by
      have i1 := mul_nonneg hhg.le (mul_nonneg hsg.le (sub_nonneg.2 hy))
      have i2 := mul_nonneg (sub_pos.2 hg1).le (mul_nonneg hsg.le h34)
      rw [f5] at i2
      have i3 : 0 ≤ (h * (1 + c - k)) * ((s + t - 1) * M0 - (s + t - 1) * M2) := by linarith
      rw [h0', h2'] at i3
      rw [hmm, hGs, hFs, hK']
      rw [hgS, hua', hth] at i2
      linarith
    have hRd : 0 < (s - 1) * mm + Gs := add_pos (mul_pos hs1 hm) hG
    have hcP := neg_pos.2 hc
    have hRn : 0 < s * mm - Fs := pos_of_mul_pos_left ((mul_pos hRd hcP).trans_le hR) hbP.le
    rcases hER with h' | h'
    · linarith
    · have i1 := mul_pos h' hcP
      have i2 := mul_nonneg (mul_pos H.hs hE0).le (sub_nonneg.2 hR)
      have i3 := mul_nonneg hRn.le (neg_nonneg.2 bd)
      linarith

/-- `0 ≤ U Y`, by the rim 02365 at the view `x5 - x1`. -/
theorem row_UY (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (L : Lt N a b h c e k s t)
    (hs1 : 0 < s - 1) (hg : 0 < 1 + c - k) (hq : a * (1 - k) - c * (1 - h) ≤ 0)
    (hCY : 0 < ⟪x 5 - x 6, x 5 - x 1⟫) (hDY : ⟪x 2 - x 3, x 5 - x 1⟫ < 0) :
    0 ≤ ⟪x 3 - x 6, x 5 - x 1⟫ := by
  by_contra hu
  push Not at hu
  have hD := stageG_D2pos N
  simp only [inner_sub_left (x _) (x _) (x 5 - x 1)] at hu hCY hDY
  refine hN.2 (Minimality.Gen.lexAny_hasInwardMotion (s0x_fac29 N.facets) N.inj (rim02365L N (q := x 5 - x 1)
    (edge_neg _ 0 (by decide) (by decide)) (edge_zero _ 1 (by decide) (by decide)) ?_
    (edge_pos _ 3 (by decide) (by decide)) (edge_neg _ 4 (by decide) (by decide))
    (edge_zero _ 5 (by decide) (by decide)) ?_ ?_ (edge_pos _ 8 (by decide) (by decide))
    (by linarith) (by linarith) (by linarith)))
  · rcases hq.lt_or_eq with hlt | heq
    · left
      rw [facing_eq, slk_023, slk_023]
      refine lt_of_lt_of_eq (mul_pos hD (neg_pos.2 hlt)) ?_
      rw [L.ha, L.hh, L.hc, L.hk]; simp; left; ring
    · right
      refine ⟨?_, edge_pos _ 2 (by decide) (by decide)⟩
      rw [facing_eq, slk_023, slk_023]
      rw [L.ha, L.hh, L.hc, L.hk] at heq
      simp at heq ⊢
      right
      linear_combination (-1 : ℝ) * heq
  · rw [facing_eq, slk_234, slk_234]
    refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos hD hg))
    rw [L.hc, L.hk]; simp; ring
  · rw [facing_eq, slk_346, slk_346]
    refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos hD hs1))
    rw [L.hs]; simp; ring

set_option linter.unusedVariables false in
/-- **Transport for `m < 1`**: the rim 1435 at `T`, the exchange, and the rim 02365 at `x5 - x1`. -/
theorem belowB (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (G : GuardT a b h c e k s t) (R : GuardB a b h c e k s t) (hL : 0 < s * (k * b + h * e) - (1 - t) * (k * a - h * c))
    (h5 : ⟪x 5 - x 1, TT x a h c e k⟫ ≤ 0) (h34 : 0 ≤ ⟪x 3 - x 4, TT x a h c e k⟫) : ⟪x 2 - x 3, QQ x h k⟫ < 0 := by
  have hqP := qP_pos N hN hOB L H G hL h34
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have hs1 := sub_pos.2 G.hs
  have hK := H.x0F4
  have hah := sub_pos.2 G.hah
  have hJ : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  have hNn : 0 < t * (k * a - h * c) + (s - 1) * (k * b + h * e) := add_pos (mul_pos H.ht hK) (mul_pos hs1 hJ)
  have hcc : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  obtain ⟨hbp, -⟩ := signsP N hOB
  have r5 : (s + t - 1) • (x 5 - x 1) = (s - 1) • (x 5 - x 6) - s • (x 4 - x 6) := by
    rw [L.hs, L.ht, N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have eP : x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) := by module
  -- depths at `P`
  have fQ := congrArg (fun y => ⟪y, x 3 - x 4⟫) (frameQ N L)
  have fY := congrArg (fun y => ⟪y, x 3 - x 4⟫) r5
  simp only [inner_sub_left (_ • _) (_ • _), real_inner_smul_left] at fQ fY
  have hYP : 0 < ⟪x 5 - x 1, x 3 - x 4⟫ := by
    have j : 0 < (t * (k * a - h * c) + (s - 1) * (k * b + h * e)) * ((s + t - 1) * ⟪x 5 - x 1, x 3 - x 4⟫) := by
      rw [fY]
      refine lt_of_lt_of_eq (add_pos (mul_pos hs1 (mul_pos hsg hqP)) (mul_pos (mul_pos hsg hK) (neg_pos.2 hbp))) ?_
      linear_combination (s - 1) * fQ
    exact pos_of_mul_pos_right (pos_of_mul_pos_right j hNn.le) hsg.le
  have hT := TT_eq N L
  have hDY : ⟪x 2 - x 3, x 5 - x 1⟫ < 0 := by
    have h5' := h5
    rw [hT, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 2 - x 3) (x 5 - x 1)] at h5'
    exact neg_of_mul_neg_right (a := a - h) (by linarith [mul_pos G.hal hYP]) hah.le
  -- the rim 02365 at `x5 - x1`
  have hCY : 0 < ⟪x 5 - x 6, x 5 - x 1⟫ := by
    have f := congrArg (fun y => ⟪x 5 - x 6, y⟫) r5
    simp only [inner_sub_right _ (_ • _) (_ • _), real_inner_smul_right] at f
    refine pos_of_mul_pos_right (a := s + t - 1) ?_ hsg.le
    rw [f, real_inner_comm (x 4 - x 6) (x 5 - x 6)]
    linarith [mul_pos hs1 hcc, mul_nonneg H.hs.le (neg_nonneg.2 hOB.2.2)]
  have hUY := row_UY N hN L hs1 G.hg R.hq hCY hDY
  -- scalars
  by_contra hd
  push Not at hd
  have f1 := congrArg (fun y => ⟪x 3 - x 6, y⟫) r5
  have f2 := congrArg (fun y => ⟪x 4 - x 6, y⟫) (frameT N L)
  have f3 := congrArg (fun y => ⟪y, TT x a h c e k⟫) r5
  have f4 := congrArg (fun y => ⟪y, TT x a h c e k⟫) (frameQ N L)
  have f5 := congrArg (fun y => ⟪x 3 - x 4, y⟫) (frameT N L)
  simp only [inner_add_right, inner_sub_right _ (_ • _) (_ • _), inner_sub_left (_ • _) (_ • _), real_inner_smul_left, real_inner_smul_right] at f1 f2 f3 f4 f5
  have f6 : ⟪QQ x h k, TT x a h c e k⟫ = (h * c + a * (1 - k)) * ⟪QQ x h k, x 3 - x 4⟫ + (a - h) * ⟪x 2 - x 3, QQ x h k⟫ := by
    rw [hT, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 2 - x 3) (QQ x h k)]
  have pB : ⟪x 4 - x 6, x 3 - x 4⟫ = ⟪x 3 - x 6, x 4 - x 6⟫ - ⟪x 4 - x 6, x 4 - x 6⟫ := by rw [eP, inner_sub_right, real_inner_comm]
  have pC : ⟪x 5 - x 6, x 3 - x 4⟫ = ⟪x 3 - x 6, x 5 - x 6⟫ - ⟪x 4 - x 6, x 5 - x 6⟫ := by
    rw [eP, inner_sub_right, real_inner_comm, real_inner_comm (x 5 - x 6) (x 4 - x 6)]
  rw [real_inner_comm (x 3 - x 6) (x 4 - x 6)] at f2
  rw [real_inner_comm (x 3 - x 6) (x 3 - x 4), real_inner_comm (x 4 - x 6) (x 3 - x 4), real_inner_comm (x 5 - x 6) (x 3 - x 4)] at f5
  have g0 := frame0 N L
  have g2 := frame2 N L
  have ex := exchP N hN hOB L G
  have h0' := congrArg (fun y => ⟪y, x 3 - x 4⟫) g0
  have h2' := congrArg (fun y => ⟪y, x 3 - x 4⟫) g2
  simp only [inner_add_left, inner_sub_left (_ • _) (_ • _), real_inner_smul_left] at h0' h2'
  obtain ⟨o1, -, o3⟩ := hOB
  exact belowB_scalar H G R h5 h34 hbp hUY hd fQ f1 f2 f3 f4 f5 f6 pB pC ex h0' h2' o1 o3

/-- **No Nopert in the region `RegionTr`.** -/
theorem tr_false (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hOB : OB6 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (R : RegionTr a b h c e k s t) : False := by
  have G := R.toGuardT
  refine endgame N hN hOB ha2 hb0 L H (add_pos (mul_pos H.ht H.x0F4) (mul_pos (sub_pos.2 G.hs) (add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)))) G.ht1 G.hg G.hhk R.hL ?_ R.hii
  rcases R.hm with h3 | ⟨h3, hB⟩
  · obtain ⟨h0, h4, h34⟩ := rowsT N hN ha2 hb0 L H G h3
    exact below N L G (qP_pos N hN hOB L H G R.hL h34) (qT_of N L H G h0 h4 h34)
  · obtain ⟨-, h5, h34⟩ := rowsT' N hN ha2 hb0 L H G h3
    exact belowB N hN hOB L H G hB R.hL h5 h34

end geom

end Minimality.H29.Transport
