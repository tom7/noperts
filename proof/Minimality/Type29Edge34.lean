module

public import Minimality.Type29RimCertX

/-!
# Type 29: everything at the view along the edge 34

Put `P = x3 - x4`.  The exchange of 3 and 4 (`Exchange.exchange`) leaves two cases at the view `P`: case A, `z6 ≤ z5` and `z0 ≤ z5`; case B, `z5 ≤ z6` and `z2 ≤ z0`.
The rim 0143 at a view `v` of its closed cone gives `⟪v, P⟫ ≤ 0` (`row34`), and `OB6` gives `0 < ⟪w, P⟫` for the `w` of `sep`.  So a case is impossible as soon as a positive combination of its rows and
of such `v` is such a `w`.  Two choices of `v` are enough here:

* `v = x3 - x2` (the edge 23).  It is in the cone when `h c ≤ a (k - 1)`.  Then `z3 ≤ z2 ≤ z0` in case B, but `z0 < z3` since `h ≤ 1`: `caseB_false23`.
* `v` = the common direction of the facets 015 and 023, when `a (k - 1) ≤ h c` and the facet 346 is seen from behind (`D3 < 0`): `caseA_false`, `caseB_false`.

`region34_false`: the second region holds no Nopert.  `caseA_of_23`: in the first region only case A is left.  No subdivision and no numbers; the metric enters only through `OB6`.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView

namespace Minimality.H29.Edge34

/-- The shape inequalities used: letters positive and the stated vertices strictly inside the stated facets. -/
structure Cvx (a b h c e k s t : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hh : 0 < h
  hc : 0 < c
  he : 0 < e
  hk : 0 < k
  hs : 0 < s
  ht : 0 < t
  hst : 1 < s + t
  x2F3 : 0 < a * e + a * (1 - k) - c * (1 - b - h)
  x0F4 : 0 < k * a - h * c
  x4F2 : 0 < (a * e + b * c) + (b * (1 - k) + e * (1 - h))
  x5F2 : 0 < (a * e + b * c) + (a * (1 - k) - c * (1 - h))
  x0F8 : 0 < (1 - t) * a - s * b - s * h + s
  x0F7 : 0 < t * a + (s - 1) * b - t * h + t
  x2F8 : 0 < (1 - t) * c + s * e - s * k + s
  x2F7 : 0 < t * (1 + c - k) - (s - 1) * e
  x24 : 0 < a * e + b * (1 + c - k) + e * (1 - h)

section scalar
variable {a b h c e k s t : ℝ}

/-- `F7` on the common direction of the facets 015 and 023. -/
def D3 (a b h c e k s t : ℝ) : ℝ :=
  (s - 1) * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + (a - h) * t * (a * (1 - k) - c * (1 - h))

theorem hk_of (H : Cvx a b h c e k s t) (h1 : h ≤ 1) (hq : a * (1 - k) - c * (1 - h) < 0) : h < k := by
  by_contra hk
  push Not at hk
  have k1 : a * (1 - h) ≤ a * (1 - k) := mul_le_mul_of_nonneg_left (by linarith) H.ha.le
  have hac : a < c := by
    by_contra hac
    push Not at hac
    have := mul_le_mul_of_nonneg_right hac (sub_nonneg.2 h1)
    linarith
  have k2 : k * a ≤ h * a := mul_le_mul_of_nonneg_right hk H.ha.le
  have k3 : h * a < h * c := mul_lt_mul_of_pos_left hac H.hh
  linarith [H.x0F4]

theorem F8_aux (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hq : a * (1 - k) - c * (1 - h) < 0) :
    0 < (1 - t) * (-(a * (1 - k) - c * (1 - h))) + s * (b * (1 - k) + e * (1 - h)) := by
  rcases le_or_gt 0 (b * (1 - k) + e * (1 - h)) with hp | hp
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ht1) (neg_pos.2 hq)) (mul_nonneg H.hs.le hp)
  · have hk1 : 1 < k := by
      by_contra hk
      push Not at hk
      have := mul_nonneg H.hb.le (sub_nonneg.2 hk)
      have := mul_nonneg H.he.le (sub_nonneg.2 h1)
      linarith
    have e1 : (1 - t) * (-(a * (1 - k) - c * (1 - h))) + s * (b * (1 - k) + e * (1 - h)) =
        (k - 1) * ((1 - t) * a - s * b - s * h + s) + (1 - h) * ((1 - t) * c + s * e - s * k + s) := by ring
    rw [e1]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hk1) H.x0F8) (mul_nonneg (sub_nonneg.2 h1) H.x2F8.le)

theorem F7_aux (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1) (hq : a * (1 - k) - c * (1 - h) < 0)
    (hD : D3 a b h c e k s t < 0) :
    t * (a * (1 - k) - c * (1 - h)) + (s - 1) * (b * (1 - k) + e * (1 - h)) ≤ 0 := by
  have h8 := F8_aux H ht1 h1 hq
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  unfold D3 at hD
  obtain ⟨q, hqq⟩ : ∃ q, q = a * (1 - k) - c * (1 - h) := ⟨_, rfl⟩
  obtain ⟨p, hpp⟩ : ∃ p, p = b * (1 - k) + e * (1 - h) := ⟨_, rfl⟩
  obtain ⟨M, hMM⟩ : ∃ M, M = a * e + b * c := ⟨_, rfl⟩
  rw [← hqq, ← hpp] at h8 ⊢
  rw [← hqq, ← hpp, ← hMM] at hD
  rw [← hqq] at hq
  rw [← hMM] at hM
  have htq : t * q < 0 := mul_neg_of_pos_of_neg H.ht hq
  rcases le_or_gt 1 s with hs | hs
  · have k1 : 0 ≤ (s - 1) * (h * M) := mul_nonneg (sub_nonneg.2 hs) (mul_pos H.hh hM).le
    have k2 : 0 ≤ h * (-(t * q)) := mul_nonneg H.hh.le (by linarith)
    have k3 : a * (t * q + (s - 1) * p) ≤ 0 := by nlinarith
    by_contra hc
    push Not at hc
    linarith [mul_pos H.ha hc]
  · rcases le_or_gt 0 p with hp | hp
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.le) hp]
    · have k1 := mul_pos H.ht h8
      have k2 : 0 < (s + t - 1) * (-p) := mul_pos (by linarith [H.hst]) (neg_pos.2 hp)
      have k3 : (1 - t) * (t * q + (s - 1) * p) < 0 := by nlinarith
      by_contra hc
      push Not at hc
      linarith [mul_pos (sub_pos.2 ht1) hc]

end scalar

section geom
variable {x : Fin 7 → ℝ³}

/-- A vertex outside a facet is on its inner side. -/
theorem inside (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {i : Fin 9} {j p : Fin 7}
    (hj : j ∈ s0x_S29 i) (hp : p ∉ s0x_S29 i) :
    0 < ffp a b h c e k s t (rimCpt a b h c e k s t p 0 - rimCpt a b h c e k s t j 0)
      (rimCpt a b h c e k s t p 1 - rimCpt a b h c e k s t j 1) (rimCpt a b h c e k s t p 2 - rimCpt a b h c e k s t j 2) i := by
  have h1 := (s0x_fac29 N.facets).hN i (x p) (x j)
  have h2 := (s0x_fac29 N.facets).zero i j hj
  have h3 := (s0x_fac29 N.facets).neg i p hp
  have e1 : x p - x j = -Y N (rimCpt a b h c e k s t p 0 - rimCpt a b h c e k s t j 0)
      (rimCpt a b h c e k s t p 1 - rimCpt a b h c e k s t j 1) (rimCpt a b h c e k s t p 2 - rimCpt a b h c e k s t j 2) := by
    rw [show x p - x j = (x p - x 1) - (x j - x 1) by abel, coord N L p, coord N L j]
    unfold Y; module
  rw [e1, inner_neg_right, inner_Y, ff_eq L, h2] at h1
  have hD := stageG_D2pos N
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonneg hD.le (neg_nonneg.2 hcon)]

theorem cvx_of (N : NF29 x) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) :
    Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := by
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have i1 := inside N L (i := 7) (j := 3) (p := 0) (by decide) (by decide)
  have i2 := inside N L (i := 8) (j := 3) (p := 2) (by decide) (by decide)
  have i3 := inside N L (i := 8) (j := 3) (p := 0) (by decide) (by decide)
  simp [ffp, rimCpt] at i1 i2 i3
  exact
  { ha := neg_pos.2 N.ha0
    hb := hb0
    hh := N.hh0
    hc := neg_pos.2 ha2
    he := neg_pos.2 N.hb2
    hk := N.hh2
    hs := N.hs
    ht := N.ht
    hst := N.hst
    x2F3 := by nlinarith [N.hE35]
    x0F4 := by nlinarith [N.hF5]
    x4F2 := by nlinarith [N.hDG4]
    x5F2 := by nlinarith [N.hDG5]
    x0F8 := by nlinarith [i3]
    x0F7 := by nlinarith [i1]
    x2F8 := by nlinarith [i2]
    x2F7 := by nlinarith [N.d234]
    x24 := by nlinarith [N.hE24] }

/-- **The row of the rim 0143 on the pair 3, 4**, at a view of its closed cone; the facets that may contain the view are 015, 023, 1456, 234. -/
theorem row34 (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) {v0 v1 v2 : ℝ}
    (f0 : 0 < ffp a b h c e k s t v0 v1 v2 0) (f1 : ffp a b h c e k s t v0 v1 v2 1 ≤ 0)
    (f2 : 0 ≤ ffp a b h c e k s t v0 v1 v2 2) (f3 : ffp a b h c e k s t v0 v1 v2 3 < 0)
    (f4 : 0 < ffp a b h c e k s t v0 v1 v2 4) (f5 : ffp a b h c e k s t v0 v1 v2 5 ≤ 0)
    (f6 : 0 ≤ ffp a b h c e k s t v0 v1 v2 6) (f7 : ffp a b h c e k s t v0 v1 v2 7 < 0)
    (f8 : ffp a b h c e k s t v0 v1 v2 8 < 0) : 0 ≤ ⟪x 3 - x 4, Y N v0 v1 v2⟫ := by
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  obtain ⟨K, hK, k0, k3, k4, k7, k8⟩ : ∃ K : ℝ, 0 < K ∧ a * e + b * c < K * ffp a b h c e k s t v0 v1 v2 0 ∧ a < K * (-ffp a b h c e k s t v0 v1 v2 3) ∧ e < K * ffp a b h c e k s t v0 v1 v2 4 ∧
      t < K * (-ffp a b h c e k s t v0 v1 v2 7) ∧ s < K * (-ffp a b h c e k s t v0 v1 v2 8) := by
    have p0 := div_pos hM f0
    have p3 := div_pos H.ha (neg_pos.2 f3)
    have p4 := div_pos H.he f4
    have p7 := div_pos H.ht (neg_pos.2 f7)
    have p8 := div_pos H.hs (neg_pos.2 f8)
    refine ⟨(a * e + b * c) / ffp a b h c e k s t v0 v1 v2 0 + a / (-ffp a b h c e k s t v0 v1 v2 3) + e / ffp a b h c e k s t v0 v1 v2 4 + t / (-ffp a b h c e k s t v0 v1 v2 7) + s / (-ffp a b h c e k s t v0 v1 v2 8) + 1, by linarith, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← div_lt_iff₀ f0]; linarith
    · rw [← div_lt_iff₀ (neg_pos.2 f3)]; linarith
    · rw [← div_lt_iff₀ f4]; linarith
    · rw [← div_lt_iff₀ (neg_pos.2 f7)]; linarith
    · rw [← div_lt_iff₀ (neg_pos.2 f8)]; linarith
  have EW : ∀ i, ffp a b h c e k s t (-v0) (-v1) (-v2) i = -ffp a b h c e k s t v0 v1 v2 i := by
    intro i; fin_cases i <;> simp [ffp] <;> ring
  have EI : ∀ i, ffp a b h c e k s t (-(K * v0)) (-(K * v1)) (-(K * v2) + 1) i =
      -(K * ffp a b h c e k s t v0 v1 v2 i) + ![a * e + b * c, a, -(a * e + b * c), -a, e, 1, -e, -t, -s] i := by
    intro i; fin_cases i <;> simp [ffp] <;> ring
  have hW : ConeW (rimSgn 0) a b h c e k s t ![-v0, -v1, -v2] := by
    intro i
    show 0 ≤ rimSgn 0 i * ffp a b h c e k s t (-v0) (-v1) (-v2) i
    rw [EW i]
    fin_cases i <;> simp [rimSgn] <;> linarith
  have hI : ConeS (rimSgn 0) a b h c e k s t ![-(K * v0), -(K * v1), -(K * v2) + 1] := by
    have m1 := mul_nonneg hK.le (neg_nonneg.2 f1)
    have m2 := mul_nonneg hK.le f2
    have m5 := mul_nonneg hK.le (neg_nonneg.2 f5)
    have m6 := mul_nonneg hK.le f6
    have ha := H.ha
    have he := H.he
    intro i
    show 0 < rimSgn 0 i * ffp a b h c e k s t (-(K * v0)) (-(K * v1)) (-(K * v2) + 1) i
    rw [EI i]
    fin_cases i <;> simp [rimSgn] <;> linarith
  have r := weak_rows N hN ha2 hb0 L 0 hI hW 3
  have e1 : Y N (-v0) (-v1) (-v2) = -Y N v0 v1 v2 := by unfold Y; module
  simp [rimPair, e1, inner_neg_right] at r
  rw [inner_sub_left]; linarith

/-- **Separation at the edge 34** from `OB6`: `F5 ≥ 0`, `F8 ≤ 0`, and `F7` of the sign of `⟪x5 - x6, P⟫`. -/
theorem sep (N : NF29 x) (hOB : OB6 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    {w0 w1 w2 : ℝ} (h5 : 0 ≤ w2) (h8 : ffp a b h c e k s t w0 w1 w2 8 ≤ 0)
    (hne : 0 < w2 ∨ ffp a b h c e k s t w0 w1 w2 8 < 0)
    (h7 : 0 ≤ ffp a b h c e k s t w0 w1 w2 7 * ⟪x 5 - x 6, x 3 - x 4⟫) : ⟪x 3 - x 4, Y N w0 w1 w2⟫ < 0 := by
  have hU : 0 < ⟪x 3 - x 6, x 3 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hB : 0 < ⟪x 4 - x 6, x 4 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hUB := hOB.1
  have hsg : 0 < s + t - 1 := by linarith [H.hst]
  have eP : x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) := by abel
  have eY : (s + t - 1) • Y N w0 w1 w2 = -(((s + t - 1) * w2) • (x 3 - x 6) +
      (ffp a b h c e k s t w0 w1 w2 8) • (x 4 - x 6) + (ffp a b h c e k s t w0 w1 w2 7) • (x 5 - x 6)) := by
    have h6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
    rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, show x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) by abel,
      show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, h6]
    simp [ffp, Y]; module
  have e1 : (s + t - 1) * ⟪x 3 - x 4, Y N w0 w1 w2⟫ = -(((s + t - 1) * w2) * (⟪x 3 - x 6, x 3 - x 6⟫ - ⟪x 3 - x 6, x 4 - x 6⟫) +
      (ffp a b h c e k s t w0 w1 w2 8) * (⟪x 3 - x 6, x 4 - x 6⟫ - ⟪x 4 - x 6, x 4 - x 6⟫) +
      (ffp a b h c e k s t w0 w1 w2 7) * ⟪x 5 - x 6, x 3 - x 4⟫) := by
    rw [← real_inner_smul_right, eY, inner_neg_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_comm (x 5 - x 6) (x 3 - x 4)]
    congr 3
    · congr 1; rw [eP, inner_sub_left, real_inner_comm (x 3 - x 6) (x 4 - x 6)]
    · congr 1; rw [eP, inner_sub_left]
  have p1 : 0 ≤ ((s + t - 1) * w2) * (⟪x 3 - x 6, x 3 - x 6⟫ - ⟪x 3 - x 6, x 4 - x 6⟫) :=
    mul_nonneg (mul_nonneg hsg.le h5) (by linarith)
  have p2 : 0 ≤ (ffp a b h c e k s t w0 w1 w2 8) * (⟪x 3 - x 6, x 4 - x 6⟫ - ⟪x 4 - x 6, x 4 - x 6⟫) :=
    mul_nonneg_of_nonpos_of_nonpos h8 (by linarith)
  have p3 : 0 < ((s + t - 1) * w2) * (⟪x 3 - x 6, x 3 - x 6⟫ - ⟪x 3 - x 6, x 4 - x 6⟫) +
      (ffp a b h c e k s t w0 w1 w2 8) * (⟪x 3 - x 6, x 4 - x 6⟫ - ⟪x 4 - x 6, x 4 - x 6⟫) := by
    rcases hne with hw | hw
    · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hsg hw) (by linarith)) p2
    · exact add_pos_of_nonneg_of_pos p1 (mul_pos_of_neg_of_neg hw (by linarith))
  by_contra hcon
  push Not at hcon
  linarith [mul_nonneg hsg.le hcon]

/-- `x_i - x_j` as a value of `Y`. -/
theorem diff_Y (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (i j : Fin 7) :
    Y N (rimCpt a b h c e k s t i 0 - rimCpt a b h c e k s t j 0) (rimCpt a b h c e k s t i 1 - rimCpt a b h c e k s t j 1)
      (rimCpt a b h c e k s t i 2 - rimCpt a b h c e k s t j 2) = -(x i - x j) := by
  rw [show x i - x j = (x i - x 1) - (x j - x 1) by abel, coord N L i, coord N L j]
  unfold Y; module

/-- **Case B is impossible when `h c ≤ a (k - 1)`**: `z3 ≤ z2` by the rim 0143 at the edge 23, `z2 ≤ z0`, and `z0 < z3` by `OB6`. -/
theorem caseB_false23 (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (h1 : h ≤ 1)
    (hJ : h * c ≤ a * (k - 1)) (hC : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0) (h20 : ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0) : False := by
  have hk1 : 1 < k := by
    by_contra hk
    push Not at hk
    nlinarith [mul_pos H.hh H.hc, mul_nonneg H.ha.le (sub_nonneg.2 hk)]
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have r := row34 N hN ha2 hb0 L H (v0 := c) (v1 := e) (v2 := 1 - k) (by simp [ffp]; nlinarith) (by simp [ffp]; nlinarith)
    (by simp [ffp]; nlinarith) (by simp [ffp]; nlinarith [H.x2F3]) (by simp [ffp]; nlinarith [H.he]) (by simp [ffp]; linarith)
    (by simp [ffp]; nlinarith) (by simp [ffp]; nlinarith [H.x2F7]) (by simp [ffp]; nlinarith [H.x2F8])
  have s1 := sep N hOB L H (w0 := a) (w1 := -b) (w2 := 1 - h) (by linarith) (by simp [ffp]; nlinarith [H.x0F8])
    (Or.inr (by simp [ffp]; nlinarith [H.x0F8])) (mul_nonneg_of_nonpos_of_nonpos (by simp [ffp]; nlinarith [H.x0F7]) hC)
  have d1 := diff_Y N L 3 2
  have d2 := diff_Y N L 3 0
  simp [rimCpt] at d1 d2
  rw [← neg_sub (x 3) (x 2)] at d1
  rw [← neg_sub (x 3) (x 0)] at d2
  rw [d1, inner_neg_right, real_inner_comm] at r
  rw [d2, inner_neg_right, real_inner_comm] at s1
  rw [show x 3 - x 0 = (x 3 - x 2) + (x 2 - x 0) by abel, inner_add_left] at s1
  linarith

/-- The common direction of the facets 015 and 023 is in the closed cone of the rim 0143. -/
theorem row_0 (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hq : a * (1 - k) - c * (1 - h) < 0) (hJ : a * (k - 1) ≤ h * c) (hD : D3 a b h c e k s t < 0) :
    0 ≤ ⟪x 3 - x 4, Y N (-(a * (a * (1 - k) - c * (1 - h)))) (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)))
      (h * (a * (1 - k) - c * (1 - h)))⟫ := by
  have hM : 0 < a * e + b * c := add_pos (mul_pos H.ha H.he) (mul_pos H.hb H.hc)
  have hH : 0 < k * b + h * e := add_pos (mul_pos H.hk H.hb) (mul_pos H.hh H.he)
  obtain ⟨v0, hv0⟩ : ∃ v, v = -(a * (a * (1 - k) - c * (1 - h))) := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v, v = h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)) := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ v, v = h * (a * (1 - k) - c * (1 - h)) := ⟨_, rfl⟩
  have e0 : ffp a b h c e k s t v0 v1 v2 0 = (k * a - h * c) * (a * e + b * c) := by rw [hv0, hv1, hv2]; simp [ffp]; ring
  have e1 : ffp a b h c e k s t v0 v1 v2 1 = 0 := by rw [hv0, hv1, hv2]; simp [ffp]; ring
  have e2 : ffp a b h c e k s t v0 v1 v2 2 = 0 := by rw [hv0, hv1, hv2]; simp [ffp]; ring
  have e3 : ffp a b h c e k s t v0 v1 v2 3 = -(a * (a * e + a * (1 - k) - c * (1 - b - h))) := by rw [hv0, hv1, hv2]; simp [ffp]; ring
  have e5 : ffp a b h c e k s t v0 v1 v2 5 = h * (a * (1 - k) - c * (1 - h)) := by rw [hv0, hv1, hv2]; simp [ffp]
  have e6 : ffp a b h c e k s t v0 v1 v2 6 = (a * e + b * (1 + c - k) + e * (1 - h)) * (h * c - a * (k - 1)) := by
    rw [hv0, hv1, hv2]; simp [ffp]; ring
  have e7 : ffp a b h c e k s t v0 v1 v2 7 = D3 a b h c e k s t := by rw [hv0, hv1, hv2]; simp [ffp, D3]; ring
  have e4 : (a * e + b * c) * ((a * e + b * c) + (b * (1 - k) + e * (1 - h))) * ffp a b h c e k s t v0 v1 v2 4 =
      e * ((a * e + b * c) + (b * (1 - k) + e * (1 - h))) * ffp a b h c e k s t v0 v1 v2 0 +
      (k * b + h * e) * (a * e + b * c) * ffp a b h c e k s t v0 v1 v2 6 := by
    rw [e0, e6, hv0, hv1, hv2]; simp [ffp]; ring
  have e8 : a * h * ffp a b h c e k s t v0 v1 v2 8 = s * h * ffp a b h c e k s t v0 v1 v2 3 +
      a * ((1 - t) * a - s * b - s * h + s) * ffp a b h c e k s t v0 v1 v2 5 := by
    rw [e3, e5, hv0, hv1, hv2]; simp [ffp]; ring
  have f0 : 0 < ffp a b h c e k s t v0 v1 v2 0 := by rw [e0]; exact mul_pos H.x0F4 hM
  have f3 : ffp a b h c e k s t v0 v1 v2 3 < 0 := by rw [e3]; exact neg_neg_of_pos (mul_pos H.ha H.x2F3)
  have f5 : ffp a b h c e k s t v0 v1 v2 5 < 0 := by rw [e5]; exact mul_neg_of_pos_of_neg H.hh hq
  have f6 : 0 ≤ ffp a b h c e k s t v0 v1 v2 6 := by rw [e6]; exact mul_nonneg H.x24.le (by linarith)
  have f4 : 0 < ffp a b h c e k s t v0 v1 v2 4 := by
    refine (mul_pos_iff_of_pos_left (mul_pos hM H.x4F2)).1 ?_
    rw [e4]
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos H.he H.x4F2) f0) (mul_nonneg (mul_pos hH hM).le f6)
  have f8 : ffp a b h c e k s t v0 v1 v2 8 < 0 := by
    by_contra hcon
    push Not at hcon
    have g1 := mul_nonneg (mul_pos H.ha H.hh).le hcon
    have g2 := mul_pos (mul_pos H.hs H.hh) (neg_pos.2 f3)
    have g3 := mul_pos (mul_pos H.ha H.x0F8) (neg_pos.2 f5)
    linarith
  rw [← hv0, ← hv1, ← hv2]
  exact row34 N hN ha2 hb0 L H f0 e1.le e2.ge f3 f4 f5.le f6 (by rw [e7]; exact hD) f8

/-- **Case A is impossible** at the common direction of the facets 015 and 023. -/
theorem caseA_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (hL : h < a)
    (hq : a * (1 - k) - c * (1 - h) < 0) (hJ : a * (k - 1) ≤ h * c) (hD : D3 a b h c e k s t < 0)
    (hC : 0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫) (h05 : ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0) : False := by
  have r := row_0 N hN ha2 hb0 L H hq hJ hD
  have r8 : 0 < (1 - t) * a - s * b - s * h + s := H.x0F8
  have hX := H.x5F2
  have d1 := diff_Y N L 0 5
  simp [rimCpt] at d1
  rw [← neg_sub (x 0) (x 5)] at d1
  have key : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β →
      0 ≤ ⟪x 3 - x 4, Y N (α * (-(a * (a * (1 - k) - c * (1 - h)))) + β * (-a))
        (α * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + β * (b - 1))
        (α * (h * (a * (1 - k) - c * (1 - h))) + β * h)⟫ := by
    intro α β hα hβ
    have e1 : ∀ p0 p1 p2 q0 q1 q2 : ℝ, Y N (α * p0 + β * q0) (α * p1 + β * q1) (α * p2 + β * q2) =
        α • Y N p0 p1 p2 + β • Y N q0 q1 q2 := by intro p0 p1 p2 q0 q1 q2; unfold Y; module
    rw [e1, d1, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right,
      real_inner_comm (x 0 - x 5) (x 3 - x 4)]
    exact add_nonneg (mul_nonneg hα r) (mul_nonneg hβ (by linarith))
  rcases le_or_gt 1 s with hs | hs
  · have k1 := key 1 (-(a * (1 - k) - c * (1 - h))) zero_le_one (by linarith)
    have e0 : 1 * (-(a * (a * (1 - k) - c * (1 - h)))) + (-(a * (1 - k) - c * (1 - h))) * (-a) = 0 := by ring
    have e1 : 1 * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + (-(a * (1 - k) - c * (1 - h))) * (b - 1) =
        (a * e + b * c) + (a * (1 - k) - c * (1 - h)) := by ring
    have e2 : 1 * (h * (a * (1 - k) - c * (1 - h))) + (-(a * (1 - k) - c * (1 - h))) * h = 0 := by ring
    rw [e0, e1, e2] at k1
    have f8 : ffp a b h c e k s t 0 ((a * e + b * c) + (a * (1 - k) - c * (1 - h))) 0 8 =
        -(s * ((a * e + b * c) + (a * (1 - k) - c * (1 - h)))) := by simp [ffp]; ring
    have f7 : ffp a b h c e k s t 0 ((a * e + b * c) + (a * (1 - k) - c * (1 - h))) 0 7 =
        (s - 1) * ((a * e + b * c) + (a * (1 - k) - c * (1 - h))) := by simp [ffp]; ring
    have hneg := mul_pos H.hs hX
    have s1 := sep N hOB L H (w0 := 0) (w1 := (a * e + b * c) + (a * (1 - k) - c * (1 - h))) (w2 := 0) le_rfl
      (by rw [f8]; linarith) (Or.inr (by rw [f8]; linarith))
      (by rw [f7]; exact mul_nonneg (mul_nonneg (sub_nonneg.2 hs) hX.le) hC)
    linarith
  · obtain ⟨β, hβ⟩ : ∃ β, β = s * ((a * e + b * c) + (a * (1 - k) - c * (1 - h))) -
        (a * (1 - k) - c * (1 - h)) * ((1 - t) * a - s * b - s * h + s) := ⟨_, rfl⟩
    have hβ0 : 0 < β := by
      rw [hβ]
      have := mul_pos H.hs hX
      have := mul_pos (neg_pos.2 hq) r8
      linarith
    have k1 := key _ β r8.le hβ0.le
    have g2 : ((1 - t) * a - s * b - s * h + s) * (h * (a * (1 - k) - c * (1 - h))) + β * h =
        h * (s * ((a * e + b * c) + (a * (1 - k) - c * (1 - h)))) := by rw [hβ]; ring
    have g2pos : 0 < ((1 - t) * a - s * b - s * h + s) * (h * (a * (1 - k) - c * (1 - h))) + β * h := by
      rw [g2]; exact mul_pos H.hh (mul_pos H.hs hX)
    refine absurd k1 (not_le.2 (sep N hOB L H g2pos.le ?_ (Or.inl g2pos) ?_))
    · refine le_of_eq ?_
      rw [hβ]; simp [ffp]; ring
    · refine mul_nonneg ?_ hC
      have e7 : ffp a b h c e k s t (((1 - t) * a - s * b - s * h + s) * (-(a * (a * (1 - k) - c * (1 - h)))) + β * (-a))
          (((1 - t) * a - s * b - s * h + s) * (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h))) + β * (b - 1))
          (((1 - t) * a - s * b - s * h + s) * (h * (a * (1 - k) - c * (1 - h))) + β * h) 7 =
          ((a * e + b * c) + (a * (1 - k) - c * (1 - h))) * ((s + t - 1) * (a - h * s)) := by
        rw [hβ]; simp [ffp]; ring
      rw [e7]
      have : h * s ≤ a := by nlinarith [H.hh, H.hs]
      exact mul_nonneg hX.le (mul_nonneg (by linarith [H.hst]) (by linarith))

/-- **Case B is impossible** at the common direction of the facets 015 and 023. -/
theorem caseB_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t) (ht1 : t < 1) (h1 : h ≤ 1)
    (hq : a * (1 - k) - c * (1 - h) < 0) (hJ : a * (k - 1) ≤ h * c) (hD : D3 a b h c e k s t < 0)
    (hC : ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0) (h20 : ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0) : False := by
  have r := row_0 N hN ha2 hb0 L H hq hJ hD
  have hk := hk_of H h1 hq
  have a8 := F8_aux H ht1 h1 hq
  have a7 := F7_aux H ht1 h1 hq hD
  have hZ := H.x0F4
  have d1 := diff_Y N L 2 0
  simp [rimCpt] at d1
  rw [← neg_sub (x 2) (x 0)] at d1
  have hβ : 0 ≤ -(a * (1 - k) - c * (1 - h)) * h := mul_nonneg (by linarith) H.hh.le
  have e1 : Y N (-((k * a - h * c) * (a * (1 - k) - c * (1 - h)))) ((k * a - h * c) * (b * (1 - k) + e * (1 - h))) 0 =
      (k - h) • Y N (-(a * (a * (1 - k) - c * (1 - h)))) (h * (a * e + b * c) + a * (b * (1 - k) + e * (1 - h)))
        (h * (a * (1 - k) - c * (1 - h))) + (-(a * (1 - k) - c * (1 - h)) * h) • Y N (-c + a) (-e - b) (k - h) := by
    unfold Y; module
  have k1 : 0 ≤ ⟪x 3 - x 4, Y N (-((k * a - h * c) * (a * (1 - k) - c * (1 - h)))) ((k * a - h * c) * (b * (1 - k) + e * (1 - h))) 0⟫ := by
    rw [e1, d1, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right,
      real_inner_comm (x 2 - x 0) (x 3 - x 4)]
    exact add_nonneg (mul_nonneg (by linarith) r) (mul_nonneg hβ (by linarith))
  have f8 : ffp a b h c e k s t (-((k * a - h * c) * (a * (1 - k) - c * (1 - h)))) ((k * a - h * c) * (b * (1 - k) + e * (1 - h))) 0 8 =
      -((k * a - h * c) * ((1 - t) * (-(a * (1 - k) - c * (1 - h))) + s * (b * (1 - k) + e * (1 - h)))) := by simp [ffp]; ring
  have f7 : ffp a b h c e k s t (-((k * a - h * c) * (a * (1 - k) - c * (1 - h)))) ((k * a - h * c) * (b * (1 - k) + e * (1 - h))) 0 7 =
      (k * a - h * c) * (t * (a * (1 - k) - c * (1 - h)) + (s - 1) * (b * (1 - k) + e * (1 - h))) := by simp [ffp]; ring
  have p8 := mul_pos hZ a8
  have s1 := sep N hOB L H le_rfl (by rw [f8]; linarith) (Or.inr (by rw [f8]; linarith))
    (mul_nonneg_of_nonpos_of_nonpos (by rw [f7]; exact mul_nonpos_of_nonneg_of_nonpos hZ.le a7) hC)
  linarith

/-- The two cases of the exchange, with the tie `⟪x5 - x6, P⟫ = 0` in either. -/
theorem cases34 (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (h1 : N.h0 < -N.a0) (h2 : N.h2 * N.b0 - N.h0 * N.b2 < N.a0 * N.b2 - N.a2 * N.b0) :
    (0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫ ∧ ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0) ∨
    (⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0) := by
  obtain ⟨E1, E2, E3⟩ := Exchange.exchange N hN hOB h1 h2
  simp only [inner_sub_left (x 0) (x 5), inner_sub_left (x 2) (x 0)]
  rcases lt_trichotomy ⟪x 5 - x 6, x 3 - x 4⟫ 0 with h | h | h
  · exact Or.inr ⟨h.le, by linarith [E2 h]⟩
  · by_cases h0 : ⟪x 0, x 3 - x 4⟫ ≤ ⟪x 5, x 3 - x 4⟫
    · exact Or.inl ⟨h.ge, by linarith⟩
    · refine Or.inr ⟨h.le, ?_⟩
      by_contra h3
      exact E3 h ⟨not_le.1 h0, by linarith [not_le.1 h3]⟩
  · exact Or.inl ⟨h.le, by linarith [E1 h]⟩

/-- **The region of the facets 015 and 023**, in the shape letters. -/
structure Region34 (a b h c e k s t : ℝ) : Prop where
  hL : h < a
  hM : b * k + h * e < a * e + b * c
  hq : a * (1 - k) < c * (1 - h)
  hJ : a * (k - 1) ≤ h * c
  hD : D3 a b h c e k s t < 0

/-- The region is not empty (an open shape of the sample, rounded). -/
example : Region34 (53/2) (1/2) (1/4) (251/4) (3/2) (3/2) (141/4) (1) := by
  constructor <;> norm_num [D3]

def Region34N (N : NF29 x) : Prop := Region34 (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t

theorem region34_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (ht1 : N.t < 1) (h1 : N.h0 ≤ 1) (R : Region34N N) : False := by
  have L : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have H := cvx_of N ha2 hb0
  rcases cases34 N hN hOB R.hL (by nlinarith [R.hM]) with ⟨hC, h05⟩ | ⟨hC, h20⟩
  · exact caseA_false N hN ha2 hb0 hOB L H R.hL (by linarith [R.hq]) R.hJ R.hD hC h05
  · exact caseB_false N hN ha2 hb0 hOB L H ht1 h1 (by linarith [R.hq]) R.hJ R.hD hC h20

/-- **Only case A is left** when `h c ≤ a (k - 1)`. -/
theorem caseA_of_23 (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0) (hOB : OB6 x)
    (h1 : N.h0 ≤ 1) (hL : N.h0 < -N.a0) (hM : N.h2 * N.b0 - N.h0 * N.b2 < N.a0 * N.b2 - N.a2 * N.b0)
    (hJ : N.h0 * (-N.a2) ≤ (-N.a0) * (N.h2 - 1)) :
    0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫ ∧ ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0 := by
  rcases cases34 N hN hOB hL hM with hA | ⟨hC, h20⟩
  · exact hA
  · exact (caseB_false23 N hN ha2 hb0 hOB ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (cvx_of N ha2 hb0) h1 hJ hC h20).elim

end geom
end Minimality.H29.Edge34
