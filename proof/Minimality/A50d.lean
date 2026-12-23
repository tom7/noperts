module

public import Minimality.A50
public import Minimality.A49s1

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.O38SubC Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b
open Minimality.A41j
open Minimality.A42lt Minimality.Split38 Minimality.A49
open Minimality.A50 Minimality.A49s1
open Filter Topology

namespace Minimality.A50d

variable {x : Fin 7 → ℝ³}

/-! Pure scalar steps of Astra A50 sec. 3 (diagonal Gram `i = j = k = 0`).
Coordinates: `x3 = (p,q,r)`, `x4 = (a,b,c)`, `x5 = (d,e,f)` in the frame `A, B, C` at `x1`; Gram `diag(g, X, Y)`. -/

/-- `d < 1` from `R.N <= 0`, `RedA` (`e + f >= 1`), `X <= Y`. -/
private theorem d_lt1 {p q r d e f g X Y : ℝ} (hp : 0 < p) (hg : 0 < g) (hX : 0 < X) (hXY : X ≤ Y)
    (hq : q < 1) (he : 0 < e) (heq : e < q) (hr : 1 < r) (hef : 1 ≤ e + f)
    (hRN : p * (d - 1) * g + (q - 1) * e * X + r * f * Y ≤ 0) : d < 1 := by
  by_contra hd; push Not at hd
  have hf : 1 - q < f := by linarith
  have h1 : 0 ≤ p * (d - 1) * g := by have := mul_nonneg hp.le (sub_nonneg.2 hd); positivity
  have hY : 0 < Y := by linarith
  have h2 : (1 - q) * e * X < r * f * Y := by
    have a1 : (1 - q) * e * X ≤ (1 - q) * X := by
      have : 0 ≤ (1 - q) * X := by have := sub_pos.2 hq; positivity
      nlinarith only [hq, this, heq]
    have a2 : (1 - q) * X ≤ (1 - q) * Y := by nlinarith only [hXY, hq]
    have a3 : (1 - q) * Y < f * Y := by nlinarith only [hX, heq, hef, hXY]
    have a4 : f * Y < r * f * Y := by have : 0 < f * Y := by nlinarith only [a2, a3, hX, hq]
                                      nlinarith only [hRN, h1, a1, a2, hq, a3, he, heq, hr, this]
    linarith
  linarith only [hRN, h1, h2]

/-- (17): `r - 1 > 1 - q`. -/
private theorem r17 {p q r d e f m : ℝ} (hp : 0 < p) (hm : 0 < m) (hd : d < 1) (heq : e < q)
    (hq : q < 1) (hef : 1 ≤ e + f) (hmf : f * m = d + e - 1) (hmr : p + q < m * (r - 1)) : 1 - q < r - 1 := by
  by_contra h; push Not at h
  have he1 : e < 1 := by linarith
  have h1 : m * (1 - e) < e := by nlinarith only [hd, hmf, hm, hef]
  have h2 : p + q < m * (1 - q) := by nlinarith only [hp, heq, hmr, h1, hm, h]
  have h3 : (p + q) * (1 - e) < m * (1 - e) * (1 - q) := by linarith only [mul_lt_mul_of_pos_right h2 (sub_pos.2 he1), h2, he1]
  have h4 : m * (1 - e) * (1 - q) < e * (1 - q) := by linarith only [mul_lt_mul_of_pos_right h1 (sub_pos.2 hq), h1, hq]
  nlinarith only [heq, h3, h4, hp, hq]

/-- (18): from the slope `(b - 1) X + l c Y <= 0` and `X <= Y`. -/
private theorem b18 {a b c l X Y : ℝ} (hb : 0 < b) (hc : 0 < c) (hl : 0 < l) (hX : 0 < X) (hXY : X ≤ Y)
    (hlb : l * b = a + c - 1) (hsl : (b - 1) * X + l * c * Y ≤ 0) :
    b < 1 ∧ c * (a + c - 1) ≤ b * (1 - b) := by
  have hY : 0 < Y := by linarith
  have hb1 : b < 1 := by
    by_contra h; push Not at h
    have : 0 < l * c * Y := by positivity
    nlinarith
  refine ⟨hb1, ?_⟩
  have h1 : l * c * Y ≤ (1 - b) * Y := by nlinarith
  have h2 : l * c ≤ 1 - b := le_of_mul_le_mul_right (by linarith) hY
  have : c * (a + c - 1) = b * (l * c) := by rw [← hlb]; ring
  rw [this]; nlinarith

/-- `q > b`. -/
private theorem qb {a b c q r s t e f : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (hqd : q = s * b + t * e) (hrd : r = s * c + t * f) (hec : b * f < e * c)
    (h17 : 1 - q < r - 1) (h18 : c * (a + c - 1) ≤ b * (1 - b)) (hb1 : b < 1) : b < q := by
  by_contra h; push Not at h
  have hcq : b * r < c * q := by
    have : c * q - b * r = t * (e * c - b * f) := by rw [hqd, hrd]; ring
    linarith only [mul_pos ht (sub_pos.2 hec), this, ht, hec]
  have hd0 : c - 1 < 1 - b := by
    by_contra h'; push Not at h'
    nlinarith only [mul_le_mul_of_nonneg_left h' hc.le, h18, h', hc, ha, hb, hb1]
  nlinarith only [hcq, hb, h17, h, hd0, hc]

/-- (21) in multiplied form: `e a τ > e (1 - a) - b (1 - d)`, with `α = d - p`, `β = q - e`, `γ = r - f`. -/
private theorem tau21 {a b c d e f g X Y s t τ xW α β γ : ℝ} (hs : 0 < s) (ht1 : t < 1) (he : 0 < e) (hd : d < 1)
    (hg : 0 < g) (hX : 0 < X) (hY : 0 < Y) (hτ : 0 < τ) (hxW : 0 < xW) (hf : 0 < f)
    (hαe : α = s * (1 - a) - (1 - t) * (1 - d)) (hβe : β = s * b - (1 - t) * e)
    (hγe : γ = s * c - (1 - t) * f) (hβ : 0 < β)
    (hWu : α * g + xW * β * X ≤ τ * γ * Y) (h19 : c * Y ≤ a * g) :
    e * (1 - a) - b * (1 - d) < e * a * τ := by
  subst hαe hβe hγe
  have hγ : τ * (s * c - (1 - t) * f) * Y ≤ τ * s * (c * Y) := by
    have : 0 ≤ τ * ((1 - t) * f) * Y := by have := sub_pos.2 ht1; positivity
    linarith only [this]
  have h2 : τ * s * (c * Y) ≤ τ * s * (a * g) := mul_le_mul_of_nonneg_left h19 (by positivity)
  have h3 : 0 < xW * (s * b - (1 - t) * e) * X := by positivity
  have hα : s * (1 - a) - (1 - t) * (1 - d) < τ * s * a := by
    have : (s * (1 - a) - (1 - t) * (1 - d)) * g < τ * s * a * g := by linarith only [hWu, hγ, h2, h3]
    exact lt_of_mul_lt_mul_right this hg.le
  have h4 : (1 - t) * e * (1 - d) ≤ s * b * (1 - d) := by
    linarith only [mul_le_mul_of_nonneg_right hβ.le (sub_pos.2 hd).le, hβ, hd]
  have h5 : s * (e * (1 - a) - b * (1 - d)) < s * (e * a * τ) := by nlinarith only [h4, he, hα]
  exact lt_of_mul_lt_mul_left h5 hs.le

/-- `J <= 0` half of the end game. -/
theorem end_Jneg {a b c d e τ xW J : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) (hc : 1 < c) (he : 0 < e)
    (hθ : 1 - d < e) (hxW : 0 < xW) (hJ : J ≤ 0)
    (h18 : c * (a + c - 1) ≤ b * (1 - b)) (h21 : e * (1 - a) - b * (1 - d) < e * a * τ)
    (h20 : a * τ = c - 1 + (b + a * xW) * J) : False := by
  have h0 : (b + a * xW) * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hJ
  have h1 : a * τ ≤ c - 1 := by linarith
  have h2 : a + (c - 1) < 1 - b := by
    have : b * (1 - b) < c * (1 - b) := mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have : c * (a + c - 1) < c * (1 - b) := by linarith
    have : a + c - 1 < 1 - b := lt_of_mul_lt_mul_left this (by linarith)
    linarith
  have h3 : e * (a * τ) ≤ e * (c - 1) := mul_le_mul_of_nonneg_left h1 he.le
  have h4 : b * (1 - d) < b * e := mul_lt_mul_of_pos_left hθ hb
  have h5 : e * (1 - a - (c - 1)) < e * b := by linarith only [h21, h3, h4]
  have h6 : 1 - a - (c - 1) < b := lt_of_mul_lt_mul_left h5 he.le
  linarith

/-- `2 c d0 <= c - b` from (18). -/
private theorem cd0 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) (hc : 1 < c)
    (h18 : c * (a + c - 1) ≤ b * (1 - b)) : 2 * c * (c - 1) ≤ c - b := by
  have h1 : c * (c - 1) ≤ b * (1 - b) := by nlinarith
  have hd0 : c - 1 < 1 - b := by nlinarith
  -- (2c - 1) d0 <= 1 - b
  rcases le_or_gt b (1/2) with h | h
  · nlinarith only [mul_le_mul_of_nonneg_right h (by linarith : (0:ℝ) ≤ c - 1), hc, h18, h, ha, hb, hd0, hb1]
  · nlinarith only [mul_le_mul_of_nonneg_left hd0.le (by linarith : (0:ℝ) ≤ 2 * b - 1), sq_nonneg (b - 1), h, h18, ha, hb1, hc, hd0, hb]

private theorem jp_wJ {p q r w i8 J : ℝ} (hp : 0 < p) (hr : 1 < r) (hJ1 : J < 1)
    (hwp : w * p = q + r - 1) (h83 : p * i8 + q * J + r = 1) : w * J < -i8 := by
  have e : p * (i8 + w * J) = (1 - r) * (1 - J) := by linear_combination h83 + J * hwp
  have : (1 - r) * (1 - J) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have : i8 + w * J < 0 := by
    by_contra h; push Not at h; linarith only [mul_nonneg hp.le h, e, this, hp, h]
  linarith

private theorem jp_Q {a b c w i8 J Q : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) (hc : 1 < c) (hJ : 0 < J)
    (hQ : Q = c - 1 + b * J) (hai : -(a * i8) = Q) (hwJ : w * J < -i8) (h19w : c ≤ w * a)
    (h18 : c * (a + c - 1) ≤ b * (1 - b)) : 2 * Q < 1 := by
  have hJc : (c - b) * J < c - 1 := by
    have e1 : c * J ≤ w * a * J := mul_le_mul_of_nonneg_right h19w hJ.le
    have e2 : a * (w * J) < a * (-i8) := mul_lt_mul_of_pos_left hwJ ha
    have e3 : w * a * J < Q := by linarith only [hai, e2]
    rw [hQ] at e3; linarith only [hQ, hai, e1, e2]
  have hcd := cd0 ha hb hb1 hc h18
  have h2 : 0 < c - b := by linarith
  have h1 : (c - b) * Q < c * (c - 1) := by
    rw [hQ]; linarith only [mul_lt_mul_of_pos_left hJc hb, hJc, hb]
  nlinarith only [hcd, hb, h1, hb1, hc]

private theorem jp_theta {p q r a c d f g Y w m J Q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hc : 1 < c) (hf : 0 < f)
    (hg : 0 < g) (hw : 0 < w) (hr : 1 < r) (hQ0 : 0 < Q) (hJ : 0 < J)
    (hwp : w * p = q + r - 1) (hmr : p + q < m * (r - 1))
    (hr1 : a * (r - 1) = p * Q - a * q * J) (h19 : c * Y ≤ a * g)
    (hNP : (1 - d) * g ≤ w * f * Y) (hrq : r - 1 < q * (c - 1)) : 1 - d < Q * (m * f) := by
  have e1 := mul_le_mul_of_nonneg_right hNP (by linarith : (0:ℝ) ≤ c)
  have e2 := mul_le_mul_of_nonneg_left h19 (by positivity : (0:ℝ) ≤ w * f)
  have h1 : (1 - d) * c * g ≤ w * f * a * g := by linarith
  have h1' : (1 - d) * c ≤ w * f * a := le_of_mul_le_mul_right h1 hg
  have e3 : a * (r - 1) < p * Q := by
    have : 0 < a * q * J := by positivity
    linarith
  have e3' : w * (a * (r - 1)) < w * (p * Q) := mul_lt_mul_of_pos_left e3 hw
  have e4 : w * p < c * q := by
    have : r - 1 < c * q - q := by linarith
    linarith
  have e4' : w * p * Q < c * q * Q := mul_lt_mul_of_pos_right e4 hQ0
  have e5 : c * q * Q < c * (m * (r - 1)) * Q := by
    have hcQ : 0 < c * Q := by positivity
    have := mul_lt_mul_of_pos_left hmr hcQ
    have : c * Q * p > 0 := by positivity
    linarith
  have h2 : (w * a) * (r - 1) < (c * m * Q) * (r - 1) := by linarith
  have h3 : w * a < c * m * Q := lt_of_mul_lt_mul_right h2 (by linarith)
  have h4 : (1 - d) * c < (Q * (m * f)) * c := by
    have := mul_lt_mul_of_pos_right h3 hf
    linarith
  exact lt_of_mul_lt_mul_right h4 (by linarith)

set_option maxHeartbeats 800000 in
/-- `J > 0` half of the end game. -/
theorem end_Jpos {p q r a b c d e f g Y w m τ xW i8 J : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) (hc : 1 < c) (he : 0 < e) (hf : 0 < f)
    (hg : 0 < g) (hw : 0 < w) (hr : 1 < r)
    (hxW : 0 < xW) (hJ : 0 < J) (hJ1 : J < 1)
    (hwp : w * p = q + r - 1) (hmf : f * m = d + e - 1) (hmr : p + q < m * (r - 1))
    (h83 : p * i8 + q * J + r = 1) (h84 : a * i8 + b * J + c = 1)
    (haq : b * p < a * q) (h17 : 1 - q < r - 1) (hpx : p * xW ≤ 1 - q)
    (h18 : c * (a + c - 1) ≤ b * (1 - b)) (h19 : c * Y ≤ a * g) (h19w : c ≤ w * a)
    (hNP : (1 - d) * g ≤ w * f * Y)
    (h21 : e * (1 - a) - b * (1 - d) < e * a * τ)
    (h20 : a * τ = c - 1 + (b + a * xW) * J) : False := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = c - 1 + b * J := ⟨_, rfl⟩
  have hwJ := jp_wJ hp hr hJ1 hwp h83
  have hai : -(a * i8) = Q := by rw [hQ]; linarith only [h84]
  have hQh := jp_Q ha hb hb1 hc hJ hQ hai hwJ h19w h18
  have hQ0 : 0 < Q := by rw [hQ]; exact add_pos (sub_pos.2 hc) (mul_pos hb hJ)
  have hr1 : a * (r - 1) = p * Q - a * q * J := by
    linear_combination a * h83 + p * hai
  have hr2 : a * (r - 1) < p * (c - 1) := by
    have : 0 < J * (a * q - b * p) := mul_pos hJ (sub_pos.2 haq)
    rw [hr1, hQ]; linarith only [this]
  have hpq : p < a * q := by
    have e1 : c * p ≤ w * a * p := mul_le_mul_of_nonneg_right h19w hp.le
    have e2 : w * a * p = a * (q + r - 1) := by rw [mul_right_comm, hwp]; ring
    linarith only [e1, e2, hr2]
  have hrq : r - 1 < q * (c - 1) := by
    have e1 : p * (c - 1) < a * q * (c - 1) := mul_lt_mul_of_pos_right hpq (by linarith)
    have e2 : a * (r - 1) < a * (q * (c - 1)) := by linarith only [hr2, e1]
    exact lt_of_mul_lt_mul_left e2 ha.le
  have hxa : a * xW < c - 1 := by
    have e1 : a * (p * xW) ≤ a * (1 - q) := mul_le_mul_of_nonneg_left hpx ha.le
    have e2 : a * (1 - q) < a * (r - 1) := mul_lt_mul_of_pos_left h17 ha
    have e3 : p * (a * xW) < p * (c - 1) := by linarith only [e1, e2, hr2]
    exact lt_of_mul_lt_mul_left e3 hp.le
  have hθ : 1 - d < Q * (m * f) :=
    jp_theta hp hq ha hc hf hg hw hr hQ0 hJ hwp hmr hr1 h19 hNP hrq
  have hmfe : m * f = e - (1 - d) := by linarith
  have hθ3 : 3 * (1 - d) < e := by
    have hm0 : 0 < m := pos_of_mul_pos_left ((add_pos hp hq).trans hmr) (sub_pos.2 hr).le
    rw [hmfe] at hθ
    have hmf0 : 0 < e - (1 - d) := hmfe ▸ mul_pos hm0 hf
    linarith only [hθ, mul_pos (sub_pos.2 hQh) hmf0]
  have hxJ : a * xW * J < c - 1 := by linarith only [hxa, mul_lt_mul_of_pos_left hJ1 (mul_pos ha hxW)]
  have hτ : a * τ < Q + (c - 1) := by
    have : a * xW * J = (a * xW) * J := rfl
    rw [h20, hQ]; linarith only [hxJ]
  have hfin : e * (1 - a) - b * (1 - d) < e * (Q + (c - 1)) := by
    have := mul_lt_mul_of_pos_left hτ he
    linarith only [this, h21]
  have hb3 : 3 * (b * (1 - d)) < b * e := by linarith only [mul_lt_mul_of_pos_left hθ3 hb]
  have hm0 : a + (c - 1) ≤ b * (1 - b) := by
    linarith only [h18, mul_nonneg (sub_pos.2 hc).le (add_pos ha (sub_pos.2 hc)).le]
  -- e (1 - a - Q - d0) < b (1 - d) < b e / 3
  have hk : e * (1 - a - Q - (c - 1)) < e * (b / 3) := by linarith only [hfin, hb3]
  have hk' : 1 - a - Q - (c - 1) < b / 3 := lt_of_mul_lt_mul_left hk he.le
  linarith only [hk', hm0, hQh, sq_nonneg (b - 2 / 3)]


/-- facet-8 endpoint of the `01234` sweep: `-l a8 - b8 > 0` (`n8(Z(-1/l)) > 0`, A50 sec. 2b). -/
theorem n8_end {p q r w l a8 b8 o8 : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 1 < r) (hl : 0 < l) (ho : 0 < o8)
    (hwl : 1 < w * l) (hwp : w * p = q + r - 1) (h83 : p * a8 + q * b8 + r * o8 = o8)
    (hJI : a8 ≤ b8) (hJ1 : b8 < o8) : 0 < -(l * a8) - b8 := by
  rcases le_or_gt b8 0 with hb | hb
  · have : (p + q) * a8 < 0 := by nlinarith only [h83, hq, hJI, hr, ho]
    have ha8 : a8 < 0 := by
      by_contra h; push Not at h; linarith only [mul_nonneg (by linarith : (0:ℝ) ≤ p + q) h, hp, hq, this, h]
    linarith only [mul_pos hl (neg_pos.2 ha8), hb, hl, ha8]
  · have e : p * (a8 + w * b8) = (r - 1) * (b8 - o8) := by linear_combination h83 + b8 * hwp
    have : p * (a8 + w * b8) < 0 := by rw [e]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have h1 : a8 + w * b8 < 0 := by
      by_contra h; push Not at h; linarith only [mul_nonneg hp.le h, this, hp, h]
    have h2 : l * a8 < -(w * l * b8) := by linarith only [mul_lt_mul_of_pos_left h1 hl, h1, hl]
    linarith only [mul_lt_mul_of_pos_right hwl hb, h2, hwl, hb]

/-- heights of the `12346` split at `Z6` (A50 (8) at `Z6`): the facet-4/6 identities. -/
theorem z6_k34 {a b c p q r o4 b4 o6 a6 c6 f64 f43 : ℝ} (hb : 0 < b) (ho4 : 0 < o4) (hc6 : 0 ≤ c6)
    (h64 : f64 < 0) (h43 : f43 < 0)
    (E44 : o4 * (a + c - 1) + b * b4 = 0) (F3 : p * a6 + q * o6 + r * c6 = o6)
    (F4 : f64 + o6 = a * a6 + b * o6 + c * c6) (G3 : f43 + o4 = (p + r) * o4 + q * b4) :
    0 < (p - a) * (a6 - c6) * b + (q - b) * ((a6 - c6) * (1 - a) + (a * a6 + b * o6 + c * c6 - a6)) := by
  have key : o4 * ((p - a) * (a6 - c6) * b + (q - b) * ((a6 - c6) * (1 - a) + (a * a6 + b * o6 + c * c6 - a6))) =
      b * (o4 * (-f64) - c6 * f43) := by
    linear_combination b * o4 * F3 + b * o4 * F4 + b * c6 * G3 + c6 * q * E44
  have : 0 < b * (o4 * (-f64) - c6 * f43) := by
    have : 0 ≤ c6 * (-f43) := mul_nonneg hc6 (by linarith)
    have : 0 < o4 * (-f64) := mul_pos ho4 (by linarith)
    exact mul_pos hb (by linarith)
  rw [← key] at this
  exact pos_of_mul_pos_right this ho4.le

theorem z6_k23 {a b c p q r o4 b4 o6 a6 c6 : ℝ} (hb : 0 < b) (ho4 : 0 < o4) (hc6 : 0 ≤ c6) (hq : q < 1)
    (hp : 0 < p) (hr : 0 < r) (hb4 : b4 < 0)
    (E44 : o4 * (a + c - 1) + b * b4 = 0) (F3 : p * a6 + q * o6 + r * c6 = o6) :
    p * (a6 - c6) * b ≤ (1 - q) * ((a6 - c6) * (1 - a) + (a * a6 + b * o6 + c * c6 - a6)) := by
  have key : o4 * ((1 - q) * ((a6 - c6) * (1 - a) + (a * a6 + b * o6 + c * c6 - a6)) - p * (a6 - c6) * b) =
      b * c6 * ((p + r) * o4 + (q - 1) * b4) := by
    linear_combination (1 - q) * c6 * E44 - b * o4 * F3
  have : 0 ≤ b * c6 * ((p + r) * o4 + (q - 1) * b4) := by
    have : 0 < (p + r) * o4 + (q - 1) * b4 := by nlinarith only [mul_pos (sub_pos.2 hq) (neg_pos.2 hb4), hq, hb4, ho4, hp, hr]
    positivity
  rw [← key] at this
  have := (mul_nonneg_iff_of_pos_left ho4).1 this
  linarith

/-! ## views -/

/-- `T = B + l C` (A50 sec. 2) -/
noncomputable def TvD (x : Fin 7 → ℝ³) : ℝ³ := (x 2 - x 1) + omega4 x • (x 6 - x 1)
/-- `α M + β H`, `M = x4 - x0`, `H = x6 - x0` -/
noncomputable def Zmh (x : Fin 7 → ℝ³) (α β : ℝ) : ℝ³ := α • (x 4 - x 0) + β • (x 6 - x 0)
/-- `Z(y) = H + y T` -/
noncomputable def Zl (x : Fin 7 → ℝ³) (y : ℝ) : ℝ³ := (x 6 - x 0) + y • TvD x

private theorem posComb2 {α β u v : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β) (hu : 0 < u) (hv : 0 < v) :
    0 < α * u + β * v := by
  rcases hα.lt_or_eq with h | h
  · have := mul_pos h hu; have := mul_nonneg hβ hv.le; linarith
  · rw [← h] at hαβ ⊢
    have : 0 < β := by linarith
    have := mul_pos this hv; linarith

private theorem cvTvD : TvD x = capView x 0 1 (omega4 x) := by unfold TvD capView; module
theorem cvZl (y : ℝ) : Zl x y = capView x (-1) y (1 + omega4 x * y) := by unfold Zl TvD capView; module
private theorem cvd1 : x 1 - x 0 = capView x (-1) 0 0 := by unfold capView; module
theorem cv62 : x 6 - x 2 = capView x 0 (-1) 1 := by unfold capView; module

private theorem ipd (hi : gI x = 0) (hj : gJ x = 0) (hk : gK x = 0) (a0 a1 a2 b0 b1 b2 : ℝ) :
    ⟪capView x a0 a1 a2, capView x b0 b1 b2⟫ = a0 * b0 * gG x + a1 * b1 * gX x + a2 * b2 * gY x := by
  rw [A49s1.gram_cv]; unfold A49s1.Gq; rw [hi, hj, hk]; ring

section geo
variable (F : S0xFac 9 s0x_S24 x)
include F

private theorem nZmh (t : Fin 9) (α β : ℝ) :
    ⟪F.N t, Zmh x α β⟫ = α * (F.f t (x 4) - F.f t (x 0)) + β * (F.f t (x 6) - F.f t (x 0)) := by
  simp only [Zmh, inner_add_right, real_inner_smul_right, A50.nvv' F]
private theorem nTv (t : Fin 9) :
    ⟪F.N t, TvD x⟫ = (F.f t (x 2) - F.f t (x 1)) + omega4 x * (F.f t (x 6) - F.f t (x 1)) := by
  simp only [TvD, inner_add_right, real_inner_smul_right, A50.nvv' F]
private theorem nZl (t : Fin 9) (y : ℝ) :
    ⟪F.N t, Zl x y⟫ = (F.f t (x 6) - F.f t (x 0)) +
      y * ((F.f t (x 2) - F.f t (x 1)) + omega4 x * (F.f t (x 6) - F.f t (x 1))) := by
  rw [Zl, inner_add_right, real_inner_smul_right, nTv F, A50.nvv' F]
private theorem ncv (t : Fin 9) (w0 w1 w2 : ℝ) :
    ⟪F.N t, capView x w0 w1 w2⟫ = w0 * (F.f t (x 0) - F.f t (x 1)) + w1 * (F.f t (x 2) - F.f t (x 1)) +
      w2 * (F.f t (x 6) - F.f t (x 1)) := by
  simp only [capView, inner_add_right, real_inner_smul_right, A50.nvv' F]

theorem cvZmh (α β : ℝ) :
    Zmh x α β = capView x (α * (Yf x 4 0 - 1) - β) (α * Yf x 4 1) (α * Yf x 4 2 + β) := by
  rw [Zmh, A49s1.vM F]; unfold capView; module
private theorem cv46 : x 6 - x 4 = capView x (-Yf x 4 0) (-Yf x 4 1) (1 - Yf x 4 2) := by
  rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, hxY F 4]; unfold capView; module
theorem cv42 : x 4 - x 2 = capView x (Yf x 4 0) (Yf x 4 1 - 1) (Yf x 4 2) := by
  rw [show x 4 - x 2 = (x 4 - x 1) - (x 2 - x 1) by abel, hxY F 4]; unfold capView; module

omit F in
private theorem hgtc (e0 e1 e2 w0 w1 w2 : ℝ) :
    Minimality.det3 (capView x e0 e1 e2) (x 1 - x 6) (capView x w0 w1 w2) =
      (e0 * w1 - e1 * w0) * Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
  A50.hgt e0 e1 e2 w0 w1 w2

/-- `n4(T) = 0`: `T` lies in the direction plane of facet `046`. -/
theorem nT4 : ⟪F.N 4, TvD x⟫ = 0 := by
  obtain ⟨-, hb, -⟩ := yf_pos' F 4 (by decide)
  rw [nTv F, F.zero 4 6 (by decide)]
  have e := f_expand F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
  have lb := A37.l_mul_b F (x := x)
  have : Yf x 4 1 * ((F.f 4 (x 2) - F.f 4 (x 1)) + omega4 x * (0 - F.f 4 (x 1))) = 0 := by
    linear_combination (-1 : ℝ) * e - F.f 4 (x 1) * lb
  exact (mul_eq_zero.1 this).resolve_left hb.ne'

/-! ## the `12346` split at `α M + β H` (tilts `-A`, `T`), base `61`, corner `2` -/

set_option maxHeartbeats 1600000 in
/-- **Split on rim `12346` at the view `α (x4 - x0) + β (x6 - x0)`**, lex tilts `x1 - x0`, `T`.  Metric-free
except for the four depth rows, which are hypotheses.  Covers A50 sec. 2a (`Z6`) and 2c (`Z(x)`, `0 <= x <= x6`). -/
theorem splitMH (ha : Yf x 4 0 < 1) (hq : Yf x 3 1 < 1) (hL : F.f 6 (x 1) < F.f 6 (x 0))
    (hw : 0 < omega3 x) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β)
    (h6 : α * (F.f 6 (x 4) - F.f 6 (x 0)) + β * (F.f 6 (x 6) - F.f 6 (x 0)) ≤ 0)
    (hk23 : Yf x 3 0 * α * Yf x 4 1 ≤ (1 - Yf x 3 1) * (α * (1 - Yf x 4 0) + β))
    (hk34 : 0 < (Yf x 3 0 - Yf x 4 0) * α * Yf x 4 1 + (Yf x 3 1 - Yf x 4 1) * (α * (1 - Yf x 4 0) + β))
    (dB : LexPos3 ⟪x 2 - x 1, Zmh x α β⟫ ⟪x 2 - x 1, x 1 - x 0⟫ ⟪x 2 - x 1, TvD x⟫)
    (dR : LexPos3 ⟪x 3 - x 2, Zmh x α β⟫ ⟪x 3 - x 2, x 1 - x 0⟫ ⟪x 3 - x 2, TvD x⟫)
    (d4 : LexPos3 ⟪x 4 - x 2, Zmh x α β⟫ ⟪x 4 - x 2, x 1 - x 0⟫ ⟪x 4 - x 2, TvD x⟫)
    (d6 : LexPos3 ⟪x 6 - x 2, Zmh x α β⟫ ⟪x 6 - x 2, x 1 - x 0⟫ ⟪x 6 - x 2, TvD x⟫) :
    Gen.SplitAny F := by
  obtain ⟨-, hb4, -⟩ := yf_pos' F 4 (by decide)
  -- facets
  have f0 : FD F (Zmh x α β) (x 1 - x 0) (TvD x) 0 := by
    refine lp_pos ?_
    rw [nZmh F, F.zero 0 0 (by decide)]
    have := posComb2 hα hβ hαβ (neg_pos.2 (F.neg 0 4 (by decide))) (neg_pos.2 (F.neg 0 6 (by decide)))
    linarith
  have f1 : FD F (Zmh x α β) (x 1 - x 0) (TvD x) 1 := by
    rcases hα.lt_or_eq with hα' | hα'
    · refine lp_pos ?_
      rw [nZmh F, F.zero 1 0 (by decide), F.zero 1 6 (by decide)]
      have := mul_pos hα' (neg_pos.2 (F.neg 1 4 (by decide)))
      linarith
    · refine lp_tie2 ?_ ?_ ?_
      · rw [nZmh F, ← hα', F.zero 1 0 (by decide), F.zero 1 6 (by decide)]; ring
      · rw [A50.nvv' F, F.zero 1 1 (by decide), F.zero 1 0 (by decide)]; ring
      · rw [nTv F, F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
        have := F.neg 1 2 (by decide)
        linarith
  have f2 : FD F (Zmh x α β) (x 1 - x 0) (TvD x) 2 := by
    refine lp_pos ?_
    rw [nZmh F, F.zero 2 0 (by decide)]
    have := posComb2 hα hβ hαβ (neg_pos.2 (F.neg 2 4 (by decide))) (neg_pos.2 (F.neg 2 6 (by decide)))
    linarith
  have f3 : FD F (Zmh x α β) (x 1 - x 0) (TvD x) 3 := by
    rcases hβ.lt_or_eq with hβ' | hβ'
    · refine lp_pos ?_
      rw [nZmh F, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]
      have := mul_pos hβ' (neg_pos.2 (F.neg 3 6 (by decide)))
      linarith
    · refine lp_tie ?_ ?_
      · rw [nZmh F, ← hβ', F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
      · rw [A50.nvv' F, F.zero 3 0 (by decide)]
        have := F.neg 3 1 (by decide)
        linarith
  have f4 : FD F (Zmh x α β) (x 1 - x 0) (TvD x) 4 := by
    refine lp_tie ?_ ?_
    · rw [nZmh F, F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)]; ring
    · rw [A50.nvv' F, F.zero 4 0 (by decide)]
      have := F.neg 4 1 (by decide)
      linarith
  have f5 : FU F (Zmh x α β) (x 1 - x 0) (TvD x) 5 := by
    refine lp_pos ?_
    have e := f_expand F 5 4
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
    have f50 := F.neg 5 0 (by decide)
    have hm5 : 0 < F.f 5 (x 4) - F.f 5 (x 0) := by linarith only [mul_pos (sub_pos.2 ha) (neg_pos.2 f50), e, ha, f50]
    rw [nZmh F, F.zero 5 6 (by decide)]
    have := posComb2 hα hβ hαβ hm5 (neg_pos.2 f50)
    linarith
  have f6 : FD F (Zmh x α β) (x 1 - x 0) (TvD x) 6 := by
    rcases h6.lt_or_eq with h6' | h6'
    · refine lp_pos ?_
      rw [nZmh F]; linarith
    · refine lp_tie ?_ ?_
      · rw [nZmh F]; linarith
      · rw [A50.nvv' F]; linarith
  have f7 : FU F (Zmh x α β) (x 1 - x 0) (TvD x) 7 := by
    refine lp_pos ?_
    have e := f_expand F 7 4
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e
    have c7 := cA7_eq F
    have h1 := F.neg 7 1 (by decide)
    obtain ⟨-, hb4', hc4'⟩ := yf_pos' F 4 (by decide)
    have hm7 : 0 < F.f 7 (x 4) - F.f 7 (x 0) := by
      nlinarith only [mul_pos (neg_pos.2 h1) (mul_pos (sub_pos.2 ha) hw),
        mul_pos (neg_pos.2 h1) hb4', mul_pos (neg_pos.2 h1) hc4', e, h1, ha, hw, hb4', hc4', c7]
    rw [nZmh F, F.zero 7 6 (by decide)]
    have := posComb2 hα hβ hαβ hm7 (neg_pos.2 (F.neg 7 0 (by decide)))
    linarith
  have f8 : FU F (Zmh x α β) (x 1 - x 0) (TvD x) 8 := by
    refine lp_pos ?_
    rw [nZmh F, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]
    have := posComb2 hα hβ hαβ (neg_pos.2 (F.neg 8 0 (by decide))) (neg_pos.2 (F.neg 8 0 (by decide)))
    linarith
  have hfac : ∀ t : Fin 9, LexPos3 (if pat12346 t then ⟪F.N t, Zmh x α β⟫ else -⟪F.N t, Zmh x α β⟫)
      (if pat12346 t then ⟪F.N t, x 1 - x 0⟫ else -⟪F.N t, x 1 - x 0⟫)
      (if pat12346 t then ⟪F.N t, TvD x⟫ else -⟪F.N t, TvD x⟫) := by
    intro t
    fin_cases t
    · simpa [pat12346] using f0
    · simpa [pat12346] using f1
    · simpa [pat12346] using f2
    · simpa [pat12346] using f3
    · simpa [pat12346] using f4
    · simpa [pat12346] using f5
    · simpa [pat12346] using f6
    · simpa [pat12346] using f7
    · simpa [pat12346] using f8
  -- the frame
  have hΔ : Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := Minimality.T24.FacetCap.frameJ_ne F
  set Δ := Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) with hΔdef
  have hΔ2 : 0 < Δ * Δ := mul_self_pos.2 hΔ
  have hbase : x (c12346 (4 + 1)) - x (c12346 4) = x 1 - x 6 := rfl
  have cZ := cvZmh F α β
  have hκ : 0 < α * (1 - Yf x 4 0) + β * 1 := posComb2 hα hβ hαβ (sub_pos.2 ha) one_pos
  have neg1 : ∀ y : ℝ³, -1 * ⟪x 1 - x 2, y⟫ = ⟪x 2 - x 1, y⟫ := by
    intro y; rw [show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_left]; ring
  set σ : ℝ := -Δ with hσ
  refine Gen.splitAny_of_lex3 F (by norm_num) c12346 c12346_inj pat12346 A50.cyc12346_ok
    (Zmh x α β) (x 1 - x 0) (TvD x) hfac 4 1 (by decide) (by decide) σ ?_
  intro i hi j hj hjc
  rcases A50.rows12346 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · refine A50.row_mk3 _ _ _ _ σ (-1) (dep := x 1 - x 2) (E := x 2 - x 1) ?_ (Or.inl ?_)
    · rw [neg1, neg1, neg1]; exact dB
    · rw [hbase, A49s1.cvB, cZ, hgtc, hσ]; convert mul_pos hκ hΔ2 using 1; ring
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 3 - x 2) (E := x 3 - x 2) ?_ ?_
    · rw [one_mul, one_mul, one_mul]; exact dR
    · refine A50.lex_nn2 _ _ _ ?_ ?_
      · rw [hbase, A49s1.vR F, cZ, hgtc, hσ]
        convert mul_nonneg (sub_nonneg.2 hk23) hΔ2.le using 1; ring
      · rw [hbase, A49s1.vR F, cvd1, hgtc, hσ]
        convert mul_pos (sub_pos.2 hq) hΔ2 using 1; ring
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 3 - x 2) (E := x 4 - x 3) ?_ (Or.inl ?_)
    · rw [one_mul, one_mul, one_mul]; exact dR
    · rw [hbase, A49s1.vS4 F 4 3, cZ, hgtc, hσ]; convert mul_pos hk34 hΔ2 using 1; ring
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 4 - x 2) (E := x 4 - x 3) ?_ (Or.inl ?_)
    · rw [one_mul, one_mul, one_mul]; exact d4
    · rw [hbase, A49s1.vS4 F 4 3, cZ, hgtc, hσ]; convert mul_pos hk34 hΔ2 using 1; ring
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 4 - x 2) (E := x 6 - x 4) ?_ (Or.inl ?_)
    · rw [one_mul, one_mul, one_mul]; exact d4
    · rw [hbase, cv46 F, cZ, hgtc, hσ]; convert mul_pos (mul_pos hb4 hαβ) hΔ2 using 1; ring
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 6 - x 2) (E := x 6 - x 4) ?_ (Or.inl ?_)
    · rw [one_mul, one_mul, one_mul]; exact d6
    · rw [hbase, cv46 F, cZ, hgtc, hσ]; convert mul_pos (mul_pos hb4 hαβ) hΔ2 using 1; ring

end geo

/-! ## the rim `0 1 2 3 4` (pattern `1, 4, 5, 7, 8` up) -/

def r01234 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
private theorem r01234_inj : Function.Injective r01234 := by decide
private theorem r01234_cyc : S0xCycUD s0x_S24 r01234 {1, 4, 5, 7, 8} {0, 2, 3, 6} := by decide +kernel

private theorem cl01234 (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f1 : FU F b d e 1) (f4 : FU F b d e 4) (f5 : FU F b d e 5) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (g0 : FD F b d e 0) (g2 : FD F b d e 2) (g3 : FD F b d e 3) (g6 : FD F b d e 6)
    (l04 : LL x b d e 0 4) (l43 : LL x b d e 4 3) (l32 : LL x b d e 3 2) (l21 : LL x b d e 2 1) :
    Gen.LexAny F := by
  refine gen_closer F r01234 (by norm_num) r01234_inj _ _ r01234_cyc b d e ?_ ?_
    [(0, 4), (4, 3), (3, 2), (2, 1)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [l04, l43, l32, l21]

set_option maxHeartbeats 1600000 in
/-- **The `01234` view on the far side of facet `046`** (A50 sec. 2b): at `Z(y) = H + y T`, `-1/l < y < 0`, lex tilts
`-T`, `A`; the four depth comparisons `0 < 4 < 3 < 2 < 1` are hypotheses. -/
theorem lex01234 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (ha : Yf x 4 0 < 1)
    (hKL : F.f 6 (x 6) < F.f 6 (x 0)) (hL : F.f 6 (x 1) < F.f 6 (x 0)) (hJI : 0 ≤ ⟪F.N 8, x 2 - x 0⟫)
    {y : ℝ} (hy0 : y < 0) (hy1 : -1 < omega4 x * y)
    (l04 : LL x (Zl x y) (-TvD x) (x 0 - x 1) 0 4) (l43 : LL x (Zl x y) (-TvD x) (x 0 - x 1) 4 3)
    (l32 : LL x (Zl x y) (-TvD x) (x 0 - x 1) 3 2) (l21 : LL x (Zl x y) (-TvD x) (x 0 - x 1) 2 1) :
    Gen.LexAny F := by
  have hCR := h38_dom hF
  have hl : 0 < omega4 x := (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR).2.1
  have hw : 0 < omega3 x := w_pos hCR
  have hwl : 1 < omega3 x * omega4 x :=
    Minimality.T24.Cell.cham_omega34 (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR)
  obtain ⟨hp, hq, -⟩ := yf_pos' F 3 (by decide)
  obtain ⟨-, hb, -⟩ := yf_pos' F 4 (by decide)
  have hr := h38_hr hF
  have h1y : 0 < 1 + omega4 x * y := by linarith
  have hny : 0 < -y := by linarith
  have f1 : FU F (Zl x y) (-TvD x) (x 0 - x 1) 1 := by
    refine lp_pos ?_
    rw [nZl F, F.zero 1 6 (by decide), F.zero 1 0 (by decide), F.zero 1 1 (by decide)]
    linarith only [mul_pos hny (neg_pos.2 (F.neg 1 2 (by decide))), hny]
  have f4 : FU F (Zl x y) (-TvD x) (x 0 - x 1) 4 := by
    refine lp_tie2 ?_ ?_ ?_
    · rw [Zl, inner_add_right, real_inner_smul_right, nT4 F, A50.nvv' F, F.zero 4 6 (by decide),
        F.zero 4 0 (by decide)]; ring
    · rw [inner_neg_right, nT4 F]; ring
    · rw [A50.nvv' F, F.zero 4 0 (by decide)]; linarith [F.neg 4 1 (by decide)]
  have f5 : FU F (Zl x y) (-TvD x) (x 0 - x 1) 5 := by
    refine lp_pos ?_
    rw [nZl F, F.zero 5 6 (by decide), F.zero 5 2 (by decide), F.zero 5 1 (by decide)]
    linarith [F.neg 5 0 (by decide)]
  have f7 : FU F (Zl x y) (-TvD x) (x 0 - x 1) 7 := by
    refine lp_pos ?_
    have c7 := cA7_eq F
    have h71 := F.neg 7 1 (by decide)
    have k1 : 0 < omega4 x * (1 + omega3 x + y * (1 + omega4 x)) := by
      linarith only [mul_pos (by linarith : (0:ℝ) < omega4 x * y + 1) (by linarith : (0:ℝ) < 1 + omega4 x),
        hy1, hl, hwl]
    have k : 0 < 1 + omega3 x + y * (1 + omega4 x) := pos_of_mul_pos_right k1 hl.le
    rw [nZl F, F.zero 7 6 (by decide), F.zero 7 2 (by decide)]
    linarith only [mul_pos (neg_pos.2 h71) k, c7, h71, k]
  have f8 : FU F (Zl x y) (-TvD x) (x 0 - x 1) 8 := by
    refine lp_pos ?_
    have e := f_expand F 8 3
    rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e
    have hwp := w_mul_p F
    have h81 := F.neg 8 1 (by decide)
    have h80 := F.neg 8 0 (by decide)
    have h82 := F.neg 8 2 (by decide)
    have hJI' := hJI
    rw [A50.nvv' F] at hJI'
    have hend := n8_end (p := Yf x 3 0) (q := Yf x 3 1) (r := Yf x 3 2) (w := omega3 x) (l := omega4 x)
      (a8 := F.f 8 (x 0) - F.f 8 (x 1)) (b8 := F.f 8 (x 2) - F.f 8 (x 1)) (o8 := -F.f 8 (x 1))
      hp hq hr hl (by linarith only [h81, hwl, e, hJI', h82]) (by linarith only [h81, hwl, e, hJI', h82]) hwp (by linarith only [h81, hwl, e, hJI', h82]) (by linarith only [h81, hwl, e, hJI', h82]) (by linarith only [h81, hwl, e, hJI', h82])
    rw [nZl F, F.zero 8 6 (by decide)]
    have k : 0 < omega4 x * ((0 - F.f 8 (x 0)) + y * ((F.f 8 (x 2) - F.f 8 (x 1)) + omega4 x * (0 - F.f 8 (x 1)))) := by
      linarith only [mul_pos h1y (mul_pos hl (neg_pos.2 h80)),
        mul_pos (by nlinarith : (0:ℝ) < -(omega4 x * y)) hend, hy0, hl, h1y, h80, hend]
    exact pos_of_mul_pos_right k hl.le
  have g0 : FD F (Zl x y) (-TvD x) (x 0 - x 1) 0 := by
    refine lp_pos ?_
    rw [nZl F, F.zero 0 0 (by decide), F.zero 0 2 (by decide), F.zero 0 1 (by decide)]
    linarith only [mul_pos h1y (neg_pos.2 (F.neg 0 6 (by decide))), h1y]
  have g2 : FD F (Zl x y) (-TvD x) (x 0 - x 1) 2 := by
    refine lp_pos ?_
    rw [nZl F, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
    linarith only [mul_pos h1y (neg_pos.2 (F.neg 2 6 (by decide))),
      mul_pos (mul_pos hny (by linarith : (0:ℝ) < 1 + omega4 x)) (neg_pos.2 (F.neg 2 1 (by decide))),
      h1y, hny, hl]
  have g3 : FD F (Zl x y) (-TvD x) (x 0 - x 1) 3 := by
    refine lp_pos ?_
    have e := f_expand F 3 4
    rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e
    have lb := A37.l_mul_b F (x := x)
    have key : Yf x 4 1 * ((F.f 3 (x 6) - F.f 3 (x 0)) + y * ((F.f 3 (x 2) - F.f 3 (x 1)) +
        omega4 x * (F.f 3 (x 6) - F.f 3 (x 1)))) = F.f 3 (x 6) * (Yf x 4 1 + y * (Yf x 4 0 - 1)) := by
      rw [F.zero 3 0 (by decide)]
      linear_combination y * ((F.f 3 (x 6) - F.f 3 (x 1)) * lb - e)
    have hpos : 0 < Yf x 4 1 + y * (Yf x 4 0 - 1) := by linarith only [mul_pos hny (sub_pos.2 ha), hb, hny, ha]
    have hneg : Yf x 4 1 * ((F.f 3 (x 6) - F.f 3 (x 0)) + y * ((F.f 3 (x 2) - F.f 3 (x 1)) +
        omega4 x * (F.f 3 (x 6) - F.f 3 (x 1)))) < 0 := by
      rw [key]; exact mul_neg_of_neg_of_pos (F.neg 3 6 (by decide)) hpos
    rw [nZl F]
    have := neg_of_mul_neg_right hneg hb.le
    linarith
  have g6 : FD F (Zl x y) (-TvD x) (x 0 - x 1) 6 := by
    refine lp_pos ?_
    rw [nZl F, F.zero 6 2 (by decide)]
    have h61 := F.neg 6 1 (by decide)
    have k : omega4 x * ((F.f 6 (x 6) - F.f 6 (x 0)) + y * ((0 - F.f 6 (x 1)) +
        omega4 x * (F.f 6 (x 6) - F.f 6 (x 1)))) < 0 := by
      linarith only [mul_pos h1y (mul_pos hl (sub_pos.2 hKL)),
        mul_pos (by nlinarith : (0:ℝ) < -(omega4 x * y))
          (by nlinarith [mul_pos hl (sub_pos.2 hL)] : (0:ℝ) < -(omega4 x * (F.f 6 (x 1) - F.f 6 (x 0))) - F.f 6 (x 1)),
        h1y, hl, hKL, hy0, h61, hL]
    have := neg_of_mul_neg_right k hl.le
    linarith
  exact cl01234 F _ _ _ f1 f4 f5 f7 f8 g0 g2 g3 g6 l04 l43 l32 l21

/-! ## the diagonal closure (A50 sec. 3) -/

set_option maxHeartbeats 8000000 in
/-- **A49 residue R2 (`t < 1`, `i = j = k = 0`) is empty** (Astra A50 sec. 3). -/
theorem resDiag_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : PltLeft x F s t) (ht1 : t < 1)
    (hi : gI x = 0) (hj : gJ x = 0) (hk : gK x = 0) : False := by
  have hF := h.1
  have hO := h.2.1
  have hCR := h38_dom hF
  have hnl := h38_hnl hF
  have hns := A48b.noSplit_of_dom F hCR
  have hctx := A49s1.ctx_of_pltLeft h
  have hq : Yf x 3 1 < 1 := by
    rcases (h38_hq hF).lt_or_eq with hq | hq
    · exact hq
    · exact absurd (A50.splitAny_q1_pltLeft F h hq) hns
  have hmix : HighMix x F t := by
    rcases high38_reduce_h38 hF hO with hm | hT | hQ
    · exact hm
    · exact absurd hT.2.1 (not_le.2 ht1)
    · exact absurd hQ.1 hq.ne
  obtain ⟨-, -, hpd, heq, hfr, hKL, hK0, -, -, -, -⟩ := hmix
  obtain ⟨hp, hq0, hr0⟩ := yf_pos' F 3 (by decide)
  obtain ⟨ha0, hb, hc0⟩ := yf_pos' F 4 (by decide)
  obtain ⟨hd0, he, hf⟩ := yf_pos' F 5 (by decide)
  have ha : Yf x 4 0 < 1 := h.2.2.2.2.1
  have hJI : 0 ≤ ⟪F.N 8, x 2 - x 0⟫ := h.2.2.2.2.2.1
  have hr := h38_hr hF
  have hs := h38_hs hF
  have ht0 := h38_ht hF
  have hw := w_pos hCR
  have hl : 0 < omega4 x := (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR).2.1
  have hwl : 1 < omega3 x * omega4 x :=
    Minimality.T24.Cell.cham_omega34 (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR)
  have hwp := w_mul_p F
  have hlb := A37.l_mul_b F (x := x)
  have hmf := yf52_mul_o5 F
  have hmr := Minimality.B17.m_r_gt F hF.h2
  have hm0 : 0 < o5_of x := by
    by_contra hc; push Not at hc
    linarith only [mul_nonneg (neg_nonneg.2 hc) (by linarith : (0:ℝ) ≤ Yf x 3 2 - 1), hr, heq,
      hp, he, hmr, hc]
  obtain ⟨cp, cq, cr⟩ := coords_comb_h F hF
  have hg := gG_pos F (x := x)
  have hX := gX_pos F (x := x)
  have hY := gY_pos F (x := x)
  have ip := ipd (x := x) hi hj hk
  -- facet 6 data
  have h61 := F.neg 6 1 (by decide)
  have hden : 0 < -F.f 6 (x 1) := by linarith
  have h66 : F.f 6 (x 6) < F.f 6 (x 0) := by
    have := (div_lt_div_iff_of_pos_right hden).1 hKL
    linarith
  have h66' : F.f 6 (x 1) ≤ F.f 6 (x 6) := by
    have := (le_div_iff₀ hden).1 hK0; linarith
  have hL : F.f 6 (x 1) < F.f 6 (x 0) := by linarith
  obtain ⟨E1, E2⟩ := Kc_eqs F (x := x)
  -- metric rows (diagonal)
  have hbox : omega3 x * gX x ≤ gG x := by
    have hD := hF.hD
    have e11 : Gm x 1 1 = gX x := by simp [Gm, frameGram, gX]
    have e01 : Gm x 0 1 = -gI x := by simp [Gm, frameGram, gI]
    have e00 : Gm x 0 0 = gG x := by simp [Gm, frameGram, gG]
    rw [e11, e01, e00, hi] at hD; linarith
  have hgY : gG x ≤ omega3 x * gY x := by
    have hmir := (mirror_rows hCR (h38_hq hF)).1
    have hAC : ⟪x 0 - x 1, x 6 - x 1⟫ = 0 := by have := hj; unfold gJ at this; linarith
    rw [hAC, sub_zero, sub_zero] at hmir
    unfold gG gY; exact hmir
  have hNP := (mirror_rows hCR (h38_hq hF)).2
  rw [A49s1.vN F, A49s1.cvP, ip] at hNP
  have hRN := (rows_N hCR hr).1
  rw [A49s1.vN F, A49s1.vR F, ip] at hRN
  have hRA : 1 ≤ Yf x 5 1 + Yf x 5 2 := by
    have := h.2.2.2.1
    unfold RedA R5 muG at this
    rw [hi, hj] at this
    simp at this; linarith
  obtain ⟨-, -, -, hRP⟩ := crown_pack hCR hr
  rw [A49s1.vR F, A49s1.cvP', ip] at hRP
  have hMP' : ⟪x 4 - x 0, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ ≤ 0 := by
    have hA := (Minimality.A11.crown_data_of_rgt1 hCR hr).2.2.2.1.2.2.1
    have hb' : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by simp [bE9, capView]
    rw [hb', ← sub_nonneg, ← inner_sub_left] at hA
    have e : ⟪x 4 - x 0, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ =
        -⟪x 0 - x 4, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ := by
      rw [← inner_neg_left]; congr 1; abel
    rw [e]; linarith
  rw [A49s1.vM F, A49s1.cvP', ip] at hMP'
  have hMP := (A49s1.gram_facts F hctx).2.2.2
  rw [A49s1.vM F, A49s1.cvP, ip] at hMP
  -- e c > b f
  have hec : Yf x 4 1 * Yf x 5 2 < Yf x 5 1 * Yf x 4 2 := by
    have e24 := f_expand F 2 4
    have e25 := f_expand F 2 5
    have e34 := f_expand F 3 4
    have e35 := f_expand F 3 5
    rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e24 e25
    rw [F.zero 2 5 (by decide)] at e25
    rw [F.zero 3 0 (by decide), F.zero 3 4 (by decide)] at e34
    rw [F.zero 3 0 (by decide), F.zero 3 5 (by decide)] at e35
    have n24 := F.neg 2 4 (by decide)
    have n21 := F.neg 2 1 (by decide)
    have n31 := F.neg 3 1 (by decide)
    have n32 := F.neg 3 2 (by decide)
    have := A49s1.ec_pure (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2) (d := Yf x 5 0) (e := Yf x 5 1)
      (χ := -F.f 2 (x 1)) (c2 := F.f 2 (x 6) - F.f 2 (x 1)) (σ := -F.f 3 (x 1))
      (b3 := F.f 3 (x 2) - F.f 3 (x 1)) (c3 := F.f 3 (x 6) - F.f 3 (x 1)) (by linarith only [n21, n31]) (by linarith only [n21, n31]) hf
      (by linarith only [e24, n24, e25, e34, e35, n32]) (by linarith only [e24, n24, e25, e34, e35, n32]) (by linarith only [e24, n24, e25, e34, e35, n32]) (by linarith only [e24, n24, e25, e34, e35, n32]) (by linarith only [e24, n24, e25, e34, e35, n32])
    linarith
  -- facet-4 / facet-6 raw data for the `Z6` heights
  have e44 := f_expand F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e44
  have e43 := f_expand F 4 3
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e43
  have e63 := f_expand F 6 3
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e63
  have e64 := f_expand F 6 4
  rw [F.zero 6 2 (by decide)] at e64
  have hb4 : F.f 4 (x 2) - F.f 4 (x 1) < 0 := by have := n4B_neg F hl; rwa [A50.nvv' F] at this
  have hk34 := z6_k34 (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2) (p := Yf x 3 0) (q := Yf x 3 1)
    (r := Yf x 3 2) (o4 := -F.f 4 (x 1)) (b4 := F.f 4 (x 2) - F.f 4 (x 1)) (o6 := -F.f 6 (x 1))
    (a6 := F.f 6 (x 0) - F.f 6 (x 1)) (c6 := F.f 6 (x 6) - F.f 6 (x 1)) (f64 := F.f 6 (x 4))
    (f43 := F.f 4 (x 3)) hb (by linarith only [F.neg 4 1 (by decide), h66']) (by linarith only [h66']) (F.neg 6 4 (by decide))
    (F.neg 4 3 (by decide)) (by linear_combination (-1 : ℝ) * e44) (by linear_combination (-1 : ℝ) * e63)
    (by linear_combination e64) (by linear_combination e43)
  have hk23 := z6_k23 (a := Yf x 4 0) (b := Yf x 4 1) (c := Yf x 4 2) (p := Yf x 3 0) (q := Yf x 3 1)
    (r := Yf x 3 2) (o4 := -F.f 4 (x 1)) (b4 := F.f 4 (x 2) - F.f 4 (x 1)) (o6 := -F.f 6 (x 1))
    (a6 := F.f 6 (x 0) - F.f 6 (x 1)) (c6 := F.f 6 (x 6) - F.f 6 (x 1)) hb
    (by linarith only [F.neg 4 1 (by decide), h66']) (by linarith only [h66']) hq hp hr0 hb4
    (by linear_combination (-1 : ℝ) * e44) (by linear_combination (-1 : ℝ) * e63)
  -- `t < 1`: `n6(M) > 0`
  have hβ6 : 0 < F.f 6 (x 4) - F.f 6 (x 0) := by
    have e := congrArg (fun y => ⟪F.N 6, y⟫) (h38_hx3 hF)
    simp only [inner_add_right, real_inner_smul_right, A50.nvv' F] at e
    rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at e
    have h60 := F.neg 6 0 (by decide)
    by_contra hc; push Not at hc
    linarith only [mul_nonneg hs.le (neg_nonneg.2 (by linarith : F.f 6 (x 4) - F.f 6 (x 0) ≤ 0)),
      mul_pos (sub_pos.2 ht1) (neg_pos.2 h60), hc, e, hs, ht1, h60]
  have hα6 : 0 < F.f 6 (x 0) - F.f 6 (x 6) := by linarith
  -- RM > 0, RH > 0
  have hRM : 0 < Yf x 3 0 * (Yf x 4 0 - 1) * gG x + (Yf x 3 1 - 1) * Yf x 4 1 * gX x +
      Yf x 3 2 * Yf x 4 2 * gY x := by
    have key : omega3 x * (Yf x 3 0 * (Yf x 4 0 - 1) * gG x + (Yf x 3 1 - 1) * Yf x 4 1 * gX x +
        Yf x 3 2 * Yf x 4 2 * gY x) = Yf x 3 2 * ((Yf x 4 0 - 1) * 1 * gG x + Yf x 4 1 * 0 * gX x +
        Yf x 4 2 * omega3 x * gY x) - (1 - Yf x 3 1) * ((Yf x 4 0 - 1) * 1 * gG x +
        Yf x 4 1 * omega3 x * gX x + Yf x 4 2 * 0 * gY x) := by
      linear_combination (Yf x 4 0 - 1) * gG x * hwp
    have : 0 < omega3 x * (Yf x 3 0 * (Yf x 4 0 - 1) * gG x + (Yf x 3 1 - 1) * Yf x 4 1 * gX x +
        Yf x 3 2 * Yf x 4 2 * gY x) := by
      rw [key]; linarith only [mul_pos hr0 hMP, mul_nonneg (sub_pos.2 hq).le (neg_nonneg.2 hMP')]
    exact pos_of_mul_pos_right this hw.le
  have hRH : 0 < Yf x 3 2 * gY x - Yf x 3 0 * gG x := by
    have : Yf x 3 2 * gY x - Yf x 3 0 * gG x = Yf x 3 0 * (omega3 x * gY x - gG x) + (1 - Yf x 3 1) * gY x := by
      linear_combination (-gY x) * hwp
    rw [this]; linarith only [mul_nonneg hp.le (sub_nonneg.2 hgY), mul_pos (sub_pos.2 hq) hY]
  -- (9): the split at `Z6`
  have h9 : ⟪x 4 - x 2, Zmh x (F.f 6 (x 0) - F.f 6 (x 6)) (F.f 6 (x 4) - F.f 6 (x 0))⟫ ≤ 0 := by
    by_contra hc; push Not at hc
    have hβe : F.f 6 (x 4) - F.f 6 (x 0) = Yf x 4 0 * (F.f 6 (x 0) - F.f 6 (x 1)) + Yf x 4 1 * (-F.f 6 (x 1)) +
        Yf x 4 2 * (F.f 6 (x 6) - F.f 6 (x 1)) - (F.f 6 (x 0) - F.f 6 (x 1)) := by linarith only [e64]
    refine hns (splitMH F ha hq hL hw hα6.le hβ6.le (by linarith) (le_of_eq (by ring)) ?_ ?_ ?_ ?_ (lp_pos hc) ?_)
    · rw [hβe]; linarith only [hk23]
    · rw [hβe]; linarith only [hk34]
    · refine lp_pos ?_
      rw [A49s1.cvB, cvZmh F, ip]; linarith only [mul_pos (mul_pos hα6 hb) hX]
    · refine lp_pos ?_
      rw [A49s1.vR F, cvZmh F, ip]
      linarith only [mul_pos hα6 hRM, mul_pos hβ6 hRH]
    · refine lp_pos ?_
      rw [cv62, cvZmh F, ip]
      have : 0 < omega3 x * (-(F.f 6 (x 0) - F.f 6 (x 6)) * Yf x 4 1 * gX x +
          ((F.f 6 (x 0) - F.f 6 (x 6)) * Yf x 4 2 + (F.f 6 (x 4) - F.f 6 (x 0))) * gY x) := by
        linarith [mul_pos hα6 hMP, mul_nonneg hα6.le (neg_nonneg.2 hMP'), mul_pos (mul_pos hβ6 hw) hY]
      linarith only [pos_of_mul_pos_right this hw.le]
  rw [cv42 F, cvZmh F, ip] at h9
  -- (10): the slope
  have hfT : (Yf x 4 1 - 1) * gX x + omega4 x * Yf x 4 2 * gY x ≤ 0 := by
    by_contra hfT; push Not at hfT
    have hfH : -(Yf x 4 0 * gG x) + Yf x 4 2 * gY x < 0 := by
      have key : Yf x 4 0 * ((F.f 6 (x 0) - F.f 6 (x 6)) * (Yf x 4 0 - 1) - (F.f 6 (x 4) - F.f 6 (x 0))) * gG x +
          (Yf x 4 1 - 1) * ((F.f 6 (x 0) - F.f 6 (x 6)) * Yf x 4 1) * gX x +
          Yf x 4 2 * ((F.f 6 (x 0) - F.f 6 (x 6)) * Yf x 4 2 + (F.f 6 (x 4) - F.f 6 (x 0))) * gY x =
          ((F.f 6 (x 0) - F.f 6 (x 6)) * (1 - Yf x 4 0) + (F.f 6 (x 4) - F.f 6 (x 0))) *
            (-(Yf x 4 0 * gG x) + Yf x 4 2 * gY x) +
          (F.f 6 (x 0) - F.f 6 (x 6)) * Yf x 4 1 * ((Yf x 4 1 - 1) * gX x + omega4 x * Yf x 4 2 * gY x) := by
        linear_combination (-(F.f 6 (x 0) - F.f 6 (x 6))) * Yf x 4 2 * gY x * hlb
      have hκ : 0 < (F.f 6 (x 0) - F.f 6 (x 6)) * (1 - Yf x 4 0) + (F.f 6 (x 4) - F.f 6 (x 0)) := by
        linarith only [hβ6, mul_pos hα6 (sub_pos.2 ha)]
      have h2 : 0 < (F.f 6 (x 0) - F.f 6 (x 6)) * Yf x 4 1 * ((Yf x 4 1 - 1) * gX x + omega4 x * Yf x 4 2 * gY x) :=
        mul_pos (mul_pos hα6 hb) hfT
      by_contra hc; push Not at hc
      linarith only [mul_nonneg hκ.le hc, h9, key, h2, hκ, hc]
    -- the zero `xR` of `R . Z(y)`
    have hlRT : omega4 x * (Yf x 3 2 * gY x - Yf x 3 0 * gG x) <
        (Yf x 3 1 - 1) * gX x + omega4 x * Yf x 3 2 * gY x := by
      have h1 : omega4 x * (omega3 x * (1 - Yf x 3 1) * gX x) ≤ omega4 x * (Yf x 3 0 * gG x) := by
        apply mul_le_mul_of_nonneg_left _ hl.le; linarith
      have h2 : (1 - Yf x 3 1) * gX x < omega3 x * omega4 x * ((1 - Yf x 3 1) * gX x) := by
        have := mul_pos (sub_pos.2 hq) hX
        linarith only [mul_lt_mul_of_pos_right hwl this]
      linarith only [h1, h2]
    have hRT : 0 < (Yf x 3 1 - 1) * gX x + omega4 x * Yf x 3 2 * gY x := by linarith only [hlRT, mul_pos hl hRH]
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y * ((Yf x 3 1 - 1) * gX x + omega4 x * Yf x 3 2 * gY x) =
        -(Yf x 3 2 * gY x - Yf x 3 0 * gG x) :=
      ⟨-(Yf x 3 2 * gY x - Yf x 3 0 * gG x) / ((Yf x 3 1 - 1) * gX x + omega4 x * Yf x 3 2 * gY x),
        div_mul_cancel₀ _ hRT.ne'⟩
    have hy0 : y < 0 := by
      by_contra hc; push Not at hc; linarith only [mul_nonneg hc hRT.le, hy, hRH]
    have hly : omega4 x * y * ((Yf x 3 1 - 1) * gX x + omega4 x * Yf x 3 2 * gY x) =
        -(omega4 x * (Yf x 3 2 * gY x - Yf x 3 0 * gG x)) := by
      rw [mul_assoc, hy]; ring
    have hy1 : -1 < omega4 x * y := by
      by_contra hc; push Not at hc
      linarith only [hly, hlRT, mul_le_mul_of_nonneg_right hc hRT.le]
    refine hnl (lex01234 F hF ha h66 hL hJI hy0 hy1 ?_ ?_ ?_ ?_)
    · refine ll_of_lt ?_
      have : 0 < ⟪x 4 - x 0, Zl x y⟫ := by
        rw [A49s1.vM F, cvZl, ip]
        have k : 0 < omega4 x * ((1 - Yf x 4 0) * gG x + Yf x 4 2 * gY x +
            y * (Yf x 4 1 * gX x + omega4 x * Yf x 4 2 * gY x)) := by
          have hu := mul_pos (by linarith : (0:ℝ) < omega4 x * y + 1) (mul_pos hb hX)
          have hv := mul_pos (by linarith : (0:ℝ) < omega4 x * y + 1) (mul_pos (mul_pos hl hc0) hY)
          have hw2 : Yf x 4 1 * gX x < omega4 x * ((1 - Yf x 4 0) * gG x) := by
            have := mul_le_mul_of_nonneg_left (by linarith : omega3 x * Yf x 4 1 * gX x ≤ (1 - Yf x 4 0) * gG x) hl.le
            linarith [mul_lt_mul_of_pos_right hwl (mul_pos hb hX)]
          linarith
        linarith only [pos_of_mul_pos_right k hl.le]
      rw [inner_sub_left] at this; linarith
    · refine ll_of_lt ?_
      have : 0 < ⟪x 3 - x 4, Zl x y⟫ := by
        rw [A49s1.vS4 F 3 4, cvZl, ip]
        linarith only [hy, hfH, mul_pos (neg_pos.2 hy0) hfT]
      rw [inner_sub_left] at this; linarith
    · refine ll_of_eq_lt ?_ ?_
      · have : ⟪x 3 - x 2, Zl x y⟫ = 0 := by
          rw [A49s1.vR F, cvZl, ip]; linear_combination hy
        rw [inner_sub_left] at this; linarith only [this]
      · have : 0 < ⟪x 3 - x 2, TvD x⟫ := by
          rw [A49s1.vR F, cvTvD, ip]; linarith
        rw [inner_sub_left] at this
        rw [inner_neg_right, inner_neg_right]; linarith
    · refine ll_of_lt ?_
      have : ⟪x 2 - x 1, Zl x y⟫ < 0 := by
        rw [A49s1.cvB, cvZl, ip]; linarith only [mul_neg_of_neg_of_pos hy0 hX]
      rw [inner_sub_left] at this; linarith
  -- pure steps: d < 1, (17), (18), q > b
  have hXY : gX x ≤ gY x := by
    have : omega3 x * gX x ≤ omega3 x * gY x := by linarith
    exact le_of_mul_le_mul_left this hw
  have hd1 := d_lt1 (d := Yf x 5 0) hp hg hX hXY hq he heq hr hRA (by linarith [hRN])
  have h17 := r17 hp hm0 hd1 heq hq hRA hmf hmr
  obtain ⟨hb1, h18⟩ := b18 hb hc0 hl hX hXY hlb hfT
  have hqb := qb ha0 hb hc0 ht0 cq cr hec h17 h18 hb1
  -- (16) at `H`: `c Y <= a g`
  have h16 : Yf x 4 2 * gY x ≤ Yf x 4 0 * gG x := by
    by_contra hc; push Not at hc
    refine hns (splitMH F ha hq hL hw (α := 0) (β := 1) le_rfl zero_le_one (by norm_num)
      (by linarith only [h66, hq, hqb]) (by linarith only [h66, hq, hqb]) (by linarith only [h66, hq, hqb]) ?_ ?_ ?_ ?_)
    · refine lp_tie2 ?_ ?_ ?_
      · rw [A49s1.cvB, cvZmh F, ip]; ring
      · rw [A49s1.cvB, cvd1, ip]; ring
      · rw [A49s1.cvB, cvTvD, ip]; linarith
    · refine lp_pos ?_
      rw [A49s1.vR F, cvZmh F, ip]; linarith
    · refine lp_pos ?_
      rw [cv42 F, cvZmh F, ip]; linarith
    · refine lp_pos ?_
      rw [cv62, cvZmh F, ip]; linarith
  have h19w : Yf x 4 2 ≤ omega3 x * Yf x 4 0 := by
    have : Yf x 4 2 * gY x ≤ omega3 x * Yf x 4 0 * gY x := by linarith [mul_le_mul_of_nonneg_left hgY ha0.le]
    exact le_of_mul_le_mul_right this hY
  -- the A49 intersection `W`
  obtain ⟨hη0, hη1⟩ := A49s1.eta_bds F hctx
  have hWu := A49s1.uW_nonpos F hctx
  have cvW : A49s1.Wv F = capView x (-Yf x 3 0 + A49s1.eta F * (Yf x 3 0 - Yf x 5 0))
      ((1 - Yf x 3 1) + A49s1.eta F * (Yf x 3 1 - Yf x 5 1))
      (-Yf x 3 2 + A49s1.eta F * (Yf x 3 2 - Yf x 5 2)) := by
    unfold A49s1.Wv
    rw [show x 2 - x 3 = -(x 3 - x 2) by abel, A49s1.vR F, A49s1.vS4 F 3 5]; unfold capView; module
  rw [A49s1.vS4 F 3 5, cvW, ip] at hWu
  have e8W : ⟪F.N 8, A49s1.Wv F⟫ = 0 := by
    rw [A49s1.nW F, F.zero 8 3 (by decide)]
    unfold A49s1.eta
    have hne : F.f 8 (x 5) ≠ 0 := (F.neg 8 5 (by decide)).ne
    have := div_mul_cancel₀ (F.f 8 (x 2)) hne
    linarith only [this]
  rw [cvW, ncv F, F.zero 8 6 (by decide)] at e8W
  set η := A49s1.eta F with hηdef
  have hP' : 0 < Yf x 3 0 + η * (Yf x 5 0 - Yf x 3 0) := by linarith only [hp, mul_pos hη0 (sub_pos.2 hpd)]
  obtain ⟨xW, hxW⟩ : ∃ z : ℝ, (Yf x 3 0 + η * (Yf x 5 0 - Yf x 3 0)) * z = (1 - Yf x 3 1) + η * (Yf x 3 1 - Yf x 5 1) :=
    ⟨((1 - Yf x 3 1) + η * (Yf x 3 1 - Yf x 5 1)) / (Yf x 3 0 + η * (Yf x 5 0 - Yf x 3 0)), by rw [mul_comm, div_mul_cancel₀ _ hP'.ne']⟩
  obtain ⟨τ, hτ⟩ : ∃ z : ℝ, (Yf x 3 0 + η * (Yf x 5 0 - Yf x 3 0)) * z = Yf x 3 2 - η * (Yf x 3 2 - Yf x 5 2) :=
    ⟨(Yf x 3 2 - η * (Yf x 3 2 - Yf x 5 2)) / (Yf x 3 0 + η * (Yf x 5 0 - Yf x 3 0)), by rw [mul_comm, div_mul_cancel₀ _ hP'.ne']⟩
  have h81 := F.neg 8 1 (by decide)
  have ho8 : 0 < -F.f 8 (x 1) := by linarith
  obtain ⟨i8, hi8⟩ : ∃ z : ℝ, -F.f 8 (x 1) * z = F.f 8 (x 0) - F.f 8 (x 1) :=
    ⟨(F.f 8 (x 0) - F.f 8 (x 1)) / -F.f 8 (x 1), by rw [mul_comm, div_mul_cancel₀ _ ho8.ne']⟩
  obtain ⟨J, hJ⟩ : ∃ z : ℝ, -F.f 8 (x 1) * z = F.f 8 (x 2) - F.f 8 (x 1) :=
    ⟨(F.f 8 (x 2) - F.f 8 (x 1)) / -F.f 8 (x 1), by rw [mul_comm, div_mul_cancel₀ _ ho8.ne']⟩
  have hxW0 : 0 < xW := by
    have : 0 < (Yf x 3 0 + η * (Yf x 5 0 - Yf x 3 0)) * xW := by rw [hxW]; linarith only [hq, mul_pos hη0 (sub_pos.2 heq)]
    exact pos_of_mul_pos_right this hP'.le
  have hτ0 : 0 < τ := by
    have : 0 < (Yf x 3 0 + η * (Yf x 5 0 - Yf x 3 0)) * τ := by rw [hτ]; linarith only [mul_pos hη0 hf, mul_pos (sub_pos.2 hη1) hr0]
    exact pos_of_mul_pos_right this hP'.le
  have hτ8 : τ = -i8 + xW * J := by
    have : (Yf x 3 0 + η * (Yf x 5 0 - Yf x 3 0)) * -F.f 8 (x 1) * (τ - (-i8 + xW * J)) = 0 := by
      linear_combination (-F.f 8 (x 1)) * hτ + (Yf x 3 0 + η * (Yf x 5 0 - Yf x 3 0)) * hi8 - (-F.f 8 (x 1) * J) * hxW -
        ((1 - Yf x 3 1) + η * (Yf x 3 1 - Yf x 5 1)) * hJ - e8W
    have hne : (Yf x 3 0 + η * (Yf x 5 0 - Yf x 3 0)) * -F.f 8 (x 1) ≠ 0 := (mul_pos hP' ho8).ne'
    have := (mul_eq_zero.1 this).resolve_left hne
    linarith only [this]
  have e83 := f_expand F 8 3
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e83
  have e84 := f_expand F 8 4
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e84
  have h83 : Yf x 3 0 * i8 + Yf x 3 1 * J + Yf x 3 2 = 1 := by
    have : -F.f 8 (x 1) * (Yf x 3 0 * i8 + Yf x 3 1 * J + Yf x 3 2 - 1) = 0 := by
      linear_combination Yf x 3 0 * hi8 + Yf x 3 1 * hJ - e83
    have := (mul_eq_zero.1 this).resolve_left ho8.ne'
    linarith only [this]
  have h84 : Yf x 4 0 * i8 + Yf x 4 1 * J + Yf x 4 2 = 1 := by
    have : -F.f 8 (x 1) * (Yf x 4 0 * i8 + Yf x 4 1 * J + Yf x 4 2 - 1) = 0 := by
      linear_combination Yf x 4 0 * hi8 + Yf x 4 1 * hJ - e84
    have := (mul_eq_zero.1 this).resolve_left ho8.ne'
    linarith only [this]
  have hJ1 : J < 1 := by
    have : -F.f 8 (x 1) * J < -F.f 8 (x 1) * 1 := by rw [hJ]; linarith only [F.neg 8 2 (by decide)]
    exact lt_of_mul_lt_mul_left this ho8.le
  have h20 : Yf x 4 0 * τ = Yf x 4 2 - 1 + (Yf x 4 1 + Yf x 4 0 * xW) * J := by
    rw [hτ8]; linear_combination (-1 : ℝ) * h84
  have hpx : Yf x 3 0 * xW ≤ 1 - Yf x 3 1 := by
    have hk : Yf x 3 0 * (Yf x 3 1 - Yf x 5 1) ≤ (1 - Yf x 3 1) * (Yf x 5 0 - Yf x 3 0) := by
      have : (1 - Yf x 3 1) * (Yf x 5 0 - Yf x 3 0) - Yf x 3 0 * (Yf x 3 1 - Yf x 5 1) =
          Kc F * (Yf x 3 2 * (Yf x 5 0 - Yf x 3 0) + Yf x 3 0 * (Yf x 3 2 - Yf x 5 2)) := by
        linear_combination (-Yf x 5 0) * E1 + Yf x 3 0 * E2
      have : 0 ≤ Kc F * (Yf x 3 2 * (Yf x 5 0 - Yf x 3 0) + Yf x 3 0 * (Yf x 3 2 - Yf x 5 2)) := by
        apply mul_nonneg hK0; linarith only [mul_pos hr0 (sub_pos.2 hpd), mul_pos hp (sub_pos.2 hfr), hr0, hpd, hp, hfr]
      linarith
    have : (Yf x 3 0 + η * (Yf x 5 0 - Yf x 3 0)) * (Yf x 3 0 * xW) ≤ (Yf x 3 0 + η * (Yf x 5 0 - Yf x 3 0)) * (1 - Yf x 3 1) := by
      have e : (Yf x 3 0 + η * (Yf x 5 0 - Yf x 3 0)) * (Yf x 3 0 * xW) = Yf x 3 0 * ((Yf x 3 0 + η * (Yf x 5 0 - Yf x 3 0)) * xW) := by ring
      rw [e, hxW]; linarith only [mul_le_mul_of_nonneg_left hk hη0.le]
    exact le_of_mul_le_mul_left this hP'
  have hWu' : (Yf x 5 0 - Yf x 3 0) * gG x + xW * (Yf x 3 1 - Yf x 5 1) * gX x ≤
      τ * (Yf x 3 2 - Yf x 5 2) * gY x := by
    have key : (Yf x 3 0 + η * (Yf x 5 0 - Yf x 3 0)) * ((Yf x 5 0 - Yf x 3 0) * gG x + xW * (Yf x 3 1 - Yf x 5 1) * gX x -
        τ * (Yf x 3 2 - Yf x 5 2) * gY x) =
        (Yf x 3 0 - Yf x 5 0) * (-Yf x 3 0 + η * (Yf x 3 0 - Yf x 5 0)) * gG x +
          (Yf x 3 1 - Yf x 5 1) * ((1 - Yf x 3 1) + η * (Yf x 3 1 - Yf x 5 1)) * gX x +
          (Yf x 3 2 - Yf x 5 2) * (-Yf x 3 2 + η * (Yf x 3 2 - Yf x 5 2)) * gY x := by
      linear_combination (Yf x 3 1 - Yf x 5 1) * gX x * hxW - (Yf x 3 2 - Yf x 5 2) * gY x * hτ
    have : (Yf x 3 0 + η * (Yf x 5 0 - Yf x 3 0)) * ((Yf x 5 0 - Yf x 3 0) * gG x + xW * (Yf x 3 1 - Yf x 5 1) * gX x -
        τ * (Yf x 3 2 - Yf x 5 2) * gY x) ≤ 0 := by rw [key]; linarith only [hWu]
    by_contra hc; push Not at hc
    have := mul_pos hP' (by linarith only [hc] : (0:ℝ) < (Yf x 5 0 - Yf x 3 0) * gG x + xW * (Yf x 3 1 - Yf x 5 1) * gX x -
        τ * (Yf x 3 2 - Yf x 5 2) * gY x)
    linarith only [hWu, key, this]
  have h21 := tau21 (b := Yf x 4 1) hs ht1 he hd1 hg hX hY hτ0 hxW0 hf (by linarith only [cp, cq]) (by linarith only [cq, cp])
    (by linarith only [cr]) (sub_pos.2 heq) hWu' h16
  have haq : Yf x 4 1 * Yf x 3 0 < Yf x 4 0 * Yf x 3 1 := by
    have e := f_expand F 7 4
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e
    have c7 := cA7_eq F
    have h71 := F.neg 7 1 (by decide)
    have h74 := F.neg 7 4 (by decide)
    have e' : F.f 7 (x 4) = F.f 7 (x 1) * (1 + omega3 x * Yf x 4 0 - Yf x 4 1 - Yf x 4 2) := by
      linear_combination e + Yf x 4 0 * c7
    have hw7 : 0 < omega3 x * Yf x 4 0 - Yf x 4 1 - Yf x 4 2 + 1 := by
      rw [e'] at h74
      have := pos_of_mul_neg_right h74 h71.le
      linarith only [hb1, h19w]
    have key : (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0) * (1 - J) =
        Yf x 3 0 * (omega3 x * Yf x 4 0 - Yf x 4 1 - Yf x 4 2 + 1) := by
      linear_combination (-Yf x 4 0) * hwp + (-Yf x 4 0) * h83 + Yf x 3 0 * h84
    have : 0 < (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0) * (1 - J) := by rw [key]; exact mul_pos hp hw7
    have := pos_of_mul_pos_left this (by linarith only [hJ1])
    linarith only [this]
  have hc1 : 1 < Yf x 4 2 := by
    have hJI' := hJI
    rw [A50.nvv' F] at hJI'
    have hIJ : i8 ≤ J := by
      have e : -F.f 8 (x 1) * (J - i8) = F.f 8 (x 2) - F.f 8 (x 0) := by linear_combination hJ - hi8
      by_contra hc; push Not at hc
      linarith only [mul_pos ho8 (sub_pos.2 hc), hi8, hJ, hJI', ho8, hc]
    have key : (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0) * (J - i8) =
        (Yf x 3 0 + Yf x 3 1) * (Yf x 4 2 - 1) - (Yf x 4 0 + Yf x 4 1) * (Yf x 3 2 - 1) := by
      linear_combination (Yf x 4 0 + Yf x 4 1) * h83 - (Yf x 3 0 + Yf x 3 1) * h84
    have h0 : 0 ≤ (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0) * (J - i8) :=
      mul_nonneg (by linarith only [haq, hIJ]) (by linarith only [haq, hIJ])
    have h1 : 0 < (Yf x 4 0 + Yf x 4 1) * (Yf x 3 2 - 1) := mul_pos (by linarith only [ha0, hb, hq, h17]) (by linarith only [ha0, hb, hq, h17])
    by_contra hc; push Not at hc
    linarith only [mul_nonneg (by linarith : (0:ℝ) ≤ Yf x 3 0 + Yf x 3 1) (by linarith : (0:ℝ) ≤ 1 - Yf x 4 2),
      heq, hp, he, hc, key, h0, h1]
  have hθ : 1 - Yf x 5 0 < Yf x 5 1 := by linarith only [hmf, mul_pos hf hm0]
  rcases le_or_gt J 0 with hJ0 | hJ0
  · exact end_Jneg ha0 hb hb1 hc1 he hθ hxW0 hJ0 h18 h21 h20
  · exact end_Jpos hp hq0 ha0 hb hb1 hc1 he hf hg hw hr hxW0 hJ0 hJ1 hwp hmf hmr h83 h84 haq h17 hpx
      h18 h16 h19w (by linarith only [hNP]) h21 h20

theorem resDiag : A49.ResDiag := fun _ F _ _ h ht hi hj hk => resDiag_of F h ht hi hj hk

/-! ## satisfiability instances for the reusable scalar lemmas -/

example : 0 < -((1:ℝ) * (-1)) - 0 :=
  n8_end (p := 1) (q := 1/2) (r := 2) (w := 3/2) (l := 1) (a8 := -1) (b8 := 0) (o8 := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

example := z6_k34 (a := 1/2) (b := 1/4) (c := 5/2) (p := 1) (q := 1/2) (r := 2) (o4 := 1) (b4 := -8)
    (o6 := 1) (a6 := 1/2) (c6 := 0) (f64 := -1/2) (f43 := -2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example := z6_k23 (a := 1/2) (b := 1/4) (c := 5/2) (p := 1) (q := 1/2) (r := 2) (o4 := 1) (b4 := -8)
    (o6 := 1) (a6 := 1/2) (c6 := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Minimality.A50d
