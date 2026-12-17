module

public import Mathlib.Tactic

@[expose] public section

/-!
# a592t: guards of the parallel-edge certificate on the #8 pinch (`V < 0`, `c > r`)

Frame coordinates `x3 = (p,q,r)`, `x4 = (a,b,c)`, `x5 = (d,e,f)`, `x3 - x0 = s M + t N` (so
`p - 1 = s (a-1) + t (d-1)`, `r = s c + t f`), `V = (1-d) c - (1-a) f`, `U = (p-a)/(c-r)`,
`H4 = a + c U`, `H5 = d + f U`.  Pure algebra over `ℝ`.  Carbon A592 (hand math) Prop. 1.1, 1.2, 2(a);
exact C++ test: w727/a592t (10003 strict-#8 HT orientations with `V < 0`, `c > r`: all hold).
-/

set_option autoImplicit false

namespace Minimality.A592

/-- (i) `f < c`: `t (c-f) = (s+t-1) c + (c-r)`. -/
theorem pe_f_lt_c {r c f s t : ℝ} (ht : 0 < t) (hc : 0 < c) (hst : 1 < s + t)
    (hr : r = s * c + t * f) (hrc : r < c) : f < c := by
  have e : t * (c - f) = (s + t - 1) * c + (c - r) := by rw [hr]; ring
  have : 0 < t * (c - f) := by rw [e]; nlinarith
  have := pos_of_mul_pos_right this ht.le
  linarith

/-- (iv) `p > a` (hence `U > 0`): `(c-f)(p-a) = (c-r)(d-a) - (s+t-1) V`. -/
theorem pe_p_gt_a {p r a c d f s t : ℝ} (hp : p - 1 = s * (a - 1) + t * (d - 1))
    (hr : r = s * c + t * f) (hst : 1 < s + t) (hfc : f < c) (hrc : r < c)
    (hV : (1 - d) * c - (1 - a) * f < 0) (hda : a < d) : a < p := by
  have e : (c - f) * (p - a) = (c - r) * (d - a) - (s + t - 1) * ((1 - d) * c - (1 - a) * f) := by
    have hp' : p = 1 + s * (a - 1) + t * (d - 1) := by linarith
    subst hp' hr; ring
  have h1 : 0 < (c - f) * (p - a) := by
    rw [e]; nlinarith [mul_pos (sub_pos.2 hrc) (sub_pos.2 hda), mul_pos (show 0 < s + t - 1 by linarith) (neg_pos.2 hV)]
  have := pos_of_mul_pos_right h1 (by linarith)
  linarith

/-- `d > a` from `V < 0`, `0 < c`, `f < c`, `d ≤ 1`... not needed: `(1-d) c < (1-a) f < (1-a) c`
needs `1 - a > 0`, which follows from `d ≤ 1` (here stated with `d ≤ 1`). -/
theorem pe_d_gt_a {a c d f : ℝ} (hc : 0 < c) (hf : 0 < f) (hfc : f < c) (hd : d ≤ 1)
    (hV : (1 - d) * c - (1 - a) * f < 0) : a < d := by
  have h1a : 0 < 1 - a := by
    by_contra h; replace h := not_lt.1 h
    nlinarith [mul_nonneg (sub_nonneg.2 hd) hc.le, mul_nonneg (show 0 ≤ a - 1 by linarith) hf.le]
  by_contra h; replace h := not_lt.1 h
  nlinarith [mul_pos h1a (sub_pos.2 hfc), mul_nonneg (show 0 ≤ 1 - d by linarith) hc.le,
    mul_nonneg (sub_nonneg.2 h) hc.le]

/-- (v) identities (13): `H4 - H5`, `H4 - 1`, `H4 - U`. -/
theorem pe_H4_sub_H5 {p r a c d f s t : ℝ} (hp : p - 1 = s * (a - 1) + t * (d - 1))
    (hr : r = s * c + t * f) (hrc : r < c) :
    (a + c * ((p - a) / (c - r))) - (d + f * ((p - a) / (c - r))) =
      -((s + t - 1) * ((1 - d) * c - (1 - a) * f)) / (c - r) := by
  have hne : c - r ≠ 0 := (sub_pos.2 hrc).ne'
  have hp' : p = 1 + s * (a - 1) + t * (d - 1) := by linarith
  field_simp
  subst hp' hr; ring

theorem pe_H4_sub_one {p r a c d f s t : ℝ} (hp : p - 1 = s * (a - 1) + t * (d - 1))
    (hr : r = s * c + t * f) (hrc : r < c) :
    (a + c * ((p - a) / (c - r))) - 1 = -(t * ((1 - d) * c - (1 - a) * f)) / (c - r) := by
  have hne : c - r ≠ 0 := (sub_pos.2 hrc).ne'
  have hp' : p = 1 + s * (a - 1) + t * (d - 1) := by linarith
  field_simp
  subst hp' hr; ring

theorem pe_H4_sub_U {p r a c : ℝ} (hrc : r < c) :
    (a + c * ((p - a) / (c - r))) - (p - a) / (c - r) = (a * (1 - r) - p * (1 - c)) / (c - r) := by
  have hne : c - r ≠ 0 := (sub_pos.2 hrc).ne'
  field_simp
  ring

/-- `H4 > U`: automatic for `c ≥ 1` (`a > 0`), and equivalent to `a (1-r) > p (1-c)` for `c < 1`. -/
theorem pe_H4_gt_U_of_one_le {p r a c : ℝ} (ha : 0 < a) (hrc : r < c) (hc : 1 ≤ c) (hpa : a < p) :
    (p - a) / (c - r) < a + c * ((p - a) / (c - r)) := by
  have hU : 0 < (p - a) / (c - r) := div_pos (by linarith) (by linarith)
  nlinarith

theorem pe_H4_gt_U_of_Q {p r a c : ℝ} (hrc : r < c)
    (hQ : p * (1 - c) < a * (1 - r)) :
    (p - a) / (c - r) < a + c * ((p - a) / (c - r)) := by
  have h := pe_H4_sub_U (p := p) hrc (a := a)
  have : 0 < (a * (1 - r) - p * (1 - c)) / (c - r) := div_pos (by linarith) (sub_pos.2 hrc)
  linarith

/-- (2a) `f U - (1-d) > 0` (and `c U - (1-a) > 0`) from `V < 0`, `H4 > H5` (cf. `A5Dom.heights_cons`). -/
theorem pe_fU_gt {a c d f u : ℝ} (hf : 0 < f) (hfc : f < c) (hV : (1 - d) * c - (1 - a) * f < 0)
    (h5 : d - a < (c - f) * u) : 1 - d < f * u := by
  have e1 : (c - f) * (c * u - (1 - a)) = c * ((c - f) * u - (d - a)) - ((1 - d) * c - (1 - a) * f) := by ring
  have h0 : 0 < c * u - (1 - a) := by
    have : 0 < (c - f) * (c * u - (1 - a)) := by
      rw [e1]; nlinarith [mul_pos (show 0 < c by linarith) (show 0 < (c - f) * u - (d - a) by linarith)]
    exact pos_of_mul_pos_right this (by linarith)
  have e2 : c * (f * u - (1 - d)) = f * (c * u - (1 - a)) - ((1 - d) * c - (1 - a) * f) := by ring
  have : 0 < c * (f * u - (1 - d)) := by rw [e2]; nlinarith [mul_pos hf h0]
  have := pos_of_mul_pos_right this (by linarith)
  linarith

/-- (2a) exact identity: with `f n = d + e - 1`, `J = c e - b f`, `Z = (1-a) e - b (1-d)`,
`(-V)(n + U) - (Z - J U) = (c n - (a+b-1)) (f U - (1-d))`. -/
theorem pe_v025_sub_v0345 {a b c d e f n U : ℝ} (hn : f * n = d + e - 1) :
    (-((1 - d) * c - (1 - a) * f)) * (n + U) - (((1 - a) * e - b * (1 - d)) - (c * e - b * f) * U) =
      (c * n - (a + b - 1)) * (f * U - (1 - d)) := by
  have : e = f * n - d + 1 := by linarith
  subst this; ring

/-- **`v_0345 < o5 + U`**, where `v_0345 = (Z - J U)/(-V)` is the value of `v` on the `0345` plane. -/
theorem pe_v0345_lt {a b c d e f n U : ℝ} (hn : f * n = d + e - 1)
    (hV : (1 - d) * c - (1 - a) * f < 0) (h1 : 0 < c * n - (a + b - 1)) (h2 : 0 < f * U - (1 - d)) :
    (((1 - a) * e - b * (1 - d)) - (c * e - b * f) * U) / (-((1 - d) * c - (1 - a) * f)) < n + U := by
  have hV' : 0 < -((1 - d) * c - (1 - a) * f) := by linarith
  rw [div_lt_iff₀ hV']
  have := pe_v025_sub_v0345 (a := a) (b := b) (c := c) (e := e) (U := U) hn
  nlinarith [mul_pos h1 h2]

/-- **Guards of the parallel-edge certificate** on `V < 0 ∧ c > r`: `U > 0`, `H4 > H5 = d + f U`,
`H4 > 1`, and `H4 > U` (for `c ≥ 1` automatic; for `c < 1` the named hypothesis `hQ : a (1-r) > p (1-c)`). -/
theorem pe_guards {p r a c d f s t : ℝ} (ht : 0 < t) (hst : 1 < s + t)
    (ha : 0 < a) (hc : 0 < c) (hf : 0 < f) (hd : d ≤ 1)
    (hp : p - 1 = s * (a - 1) + t * (d - 1)) (hr : r = s * c + t * f)
    (hV : (1 - d) * c - (1 - a) * f < 0) (hrc : r < c)
    (hQ : c < 1 → p * (1 - c) < a * (1 - r)) :
    0 < (p - a) / (c - r) ∧
    d + f * ((p - a) / (c - r)) < a + c * ((p - a) / (c - r)) ∧
    1 < a + c * ((p - a) / (c - r)) ∧
    (p - a) / (c - r) < a + c * ((p - a) / (c - r)) := by
  have hfc := pe_f_lt_c ht hc hst hr hrc
  have hda := pe_d_gt_a hc hf hfc hd hV
  have hpa := pe_p_gt_a hp hr hst hfc hrc hV hda
  have hcr : 0 < c - r := sub_pos.2 hrc
  have hVp : 0 < -((1 - d) * c - (1 - a) * f) := by linarith
  refine ⟨div_pos (by linarith) hcr, ?_, ?_, ?_⟩
  · have := pe_H4_sub_H5 hp hr hrc
    have h2 : 0 < -((s + t - 1) * ((1 - d) * c - (1 - a) * f)) / (c - r) :=
      div_pos (by nlinarith [mul_pos (show 0 < s + t - 1 by linarith) hVp]) hcr
    linarith
  · have := pe_H4_sub_one hp hr hrc
    have h2 : 0 < -(t * ((1 - d) * c - (1 - a) * f)) / (c - r) :=
      div_pos (by nlinarith [mul_pos ht hVp]) hcr
    linarith
  · rcases le_or_gt 1 c with h | h
    · exact pe_H4_gt_U_of_one_le ha hrc h hpa
    · exact pe_H4_gt_U_of_Q hrc (hQ h)

/-! ### Satisfiability: exact rational instance (c >= 1 branch) of the `pe_guards` hypotheses -/

example : ∃ p r a c d f s t : ℝ, 0 < t ∧ 1 < s + t ∧ 0 < a ∧ 0 < c ∧ 0 < f ∧ d ≤ 1 ∧
    p - 1 = s * (a - 1) + t * (d - 1) ∧ r = s * c + t * f ∧ (1 - d) * c - (1 - a) * f < 0 ∧ r < c ∧
    (c < 1 → p * (1 - c) < a * (1 - r)) :=
  ⟨59/80, 51/80, 1/5, 7/5, 17/20, 9/20, 3/20, 19/20, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun h => by norm_num at h⟩

