module

public import Minimality.OffBandFreeRows

@[expose] public section

/-!
# s589: T2 low half (`OffBandTies.OffBandETieLow`) -- algebra of Carbon A291, guards of L5, `s > 1`

Frame `x1 = 0, x0 = E0, x2 = E1, x6 = E2, x3 = (p,q,r), x4 = (a,b,c), x5 = (d,e,f)`,
`x3 - x0 = s (x4 - x0) + t (x5 - x0)`.  Named quantities (A291):
`X = (e-1)(a+c-1) - b(d+f)`, `Yv = (c-1)(d+e-1) - f(a+b)`, `sig = (s-1) X + t Yv` (= sigma542 up to a
positive factor), `f1 = d r - f p`, `be = r(1-e) - f(1-q)`, `g6 = p(e-1) - d(q-1)`, `d5 = f1 - g6`,
`g8 = a(1-r) - p(1-c)`, `d4 = a q - b p - g8`, `Gam = b f1 + (a+c-1) be` (Gamma_46).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandT2Guards

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.T24 Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailSplit Minimality.TailK2Close
  Minimality.TailK2Wire Minimality.TailLam2Split Minimality.TailFlipFacet Minimality.OffBandWlog
  Minimality.CoverOB1 Minimality.HeadMirrorMid Minimality.T24.Corner Minimality.Frame Minimality.H21
  Minimality.T24.Stmt Minimality.TailWire Minimality.T24.ChamberAssembly
  Minimality.EdgeTilt Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.TailMirror Minimality.OpenSeven
  Minimality.TailAssembly Minimality.T24.M4 Minimality.TailEVT
  Minimality.OffBandView36 Minimality.OffBandDepths Minimality.OffBandShape Minimality.OffBandTies

/-! ## (1) A291 identities (all ring) -/

section ids
variable (a b c d e f s t : ℝ)

/-- (I-s1): `(1 - s) n7(x5) + s sig = (s + t - 1) gdet_mirror`. -/
theorem id_s1 :
    let p := 1 + s*(a-1) + t*(d-1); let q := s*b + t*e; let r := s*c + t*f
    (1 - s) * (-(q + r - 1) * d + p * (e + f - 1)) +
      s * ((s-1)*((e-1)*(a+c-1) - b*(d+f)) + t*((c-1)*(d+e-1) - f*(a+b))) =
      (s + t - 1) * ((r - 1) * (d + e - 1) - f * (p + q)) := by
  intro p q r; simp only [p, q, r]; ring

/-- `Gamma_46 = -r X + f gdet_tail`. -/
theorem id_gam :
    let p := 1 + s*(a-1) + t*(d-1); let q := s*b + t*e; let r := s*c + t*f
    b * (d*r - f*p) + (a+c-1) * (r*(1-e) - f*(1-q)) =
      -r * ((e-1)*(a+c-1) - b*(d+f)) + f * ((q-1)*(a+c-1) - b*(p+r)) := by
  intro p q r; simp only [p, q, r]; ring

/-- (I-R5b): `W f1 + p be = r d5`. -/
theorem id_r5b :
    let p := 1 + s*(a-1) + t*(d-1); let q := s*b + t*e; let r := s*c + t*f
    (q + r - 1) * (d*r - f*p) + p * (r*(1-e) - f*(1-q)) =
      r * ((d*r - f*p) - (p*(e-1) - d*(q-1))) := by
  intro p q r; simp only [p, q, r]; ring

/-- (I-R5c) with `sigma = 0` not yet used. -/
theorem id_r5c :
    let p := 1 + s*(a-1) + t*(d-1); let q := s*b + t*e; let r := s*c + t*f
    (-(a*(1-r) - p*(1-c))) * (-(b * (d*r - f*p) + (a+c-1) * (r*(1-e) - f*(1-q)))) =
      (d*r - f*p) * (1 - c) * (q*(a+c-1) - b*(p+r-1)) +
        (a+c-1) * (r * ((s-1)*((e-1)*(a+c-1) - b*(d+f)) + t*((c-1)*(d+e-1) - f*(a+b))) +
          f * (a*q - b*p - (a*(1-r) - p*(1-c)))) := by
  intro p q r; simp only [p, q, r]; ring

/-- (I-H54), vector form: `(-be)(Y2 - Y5) + (e - 1) R5 = f (-g6, 0, be)`, so
`(-be) P4 + (e-1) L5 = f <Y3 - Y4, (-g6, 0, be)>_G` for every `G`. -/
theorem id_h54 :
    let p := 1 + s*(a-1) + t*(d-1); let q := s*b + t*e; let r := s*c + t*f
    let be := r*(1-e) - f*(1-q); let f1 := d*r - f*p; let g6 := p*(e-1) - d*(q-1)
    (-be) * (0 - d) + (e-1) * f1 = f * (-g6) ∧ (-be) * (1 - e) + (e-1) * (-be) = 0 ∧
      (-be) * (0 - f) + (e-1) * 0 = f * be := by
  intro p q r be f1 g6; simp only [p, q, r, be, f1, g6]; refine ⟨by ring, by ring, by ring⟩

/-- The four `g6` factorizations of A291 1A. -/
theorem id_w0 :
    let p := 1 + s*(a-1) + t*(d-1); let q := s*b + t*e; let r := s*c + t*f
    let be := r*(1-e) - f*(1-q); let f1 := d*r - f*p; let g6 := p*(e-1) - d*(q-1)
    p*(q-e) - (q-1)*(p-d) = -g6 ∧ f1*(e-1) + d*be = -f*g6 ∧ -p*be - (q-1)*f1 = r*g6 := by
  intro p q r be f1 g6; simp only [p, q, r, be, f1, g6]; refine ⟨by ring, by ring, by ring⟩

/-- A291 3B(ii): `(s-1)(q d - p(e-1)) + s sig = (s c - 1)(t d + (s+t-1)(e-1)) - s f((s+t-1) b + t a)`. -/
theorem id_qd :
    let p := 1 + s*(a-1) + t*(d-1); let q := s*b + t*e
    (s-1)*(q*d - p*(e-1)) + s*((s-1)*((e-1)*(a+c-1) - b*(d+f)) + t*((c-1)*(d+e-1) - f*(a+b))) =
      (s*c - 1)*(t*d + (s+t-1)*(e-1)) - s*f*((s+t-1)*b + t*a) := by
  intro p q; simp only [p, q]; ring

end ids

/-! ## (2) `s > 1` on T2 -/

/-- Pure form of A291 Cor. 2.2: `n7(x5) < 0`, `gdet_mirror > 0`, `sig = 0` give `s > 1`. -/
theorem s_gt_one_alg {a b c d e f s t : ℝ} (hst : 0 < s + t - 1)
    (hn7 : -((s*b + t*e) + (s*c + t*f) - 1) * d + (1 + s*(a-1) + t*(d-1)) * (e + f - 1) < 0)
    (hgm : 0 < ((s*c + t*f) - 1) * (d + e - 1) - f * ((1 + s*(a-1) + t*(d-1)) + (s*b + t*e)))
    (hσ : (s-1)*((e-1)*(a+c-1) - b*(d+f)) + t*((c-1)*(d+e-1) - f*(a+b)) = 0) : 1 < s := by
  have h := id_s1 a b c d e f s t
  simp only at h
  rw [hσ, mul_zero, add_zero] at h
  by_contra hn; push Not at hn
  linarith only [h, mul_nonneg (sub_nonneg.2 hn) (neg_nonneg.2 hn7.le), mul_pos hst hgm]

/-- Lean-wired: `s > 1` on T2 (from `tie_data`; strict `<N2, x6 - x3> > 0` from `g' < 0`). -/
theorem s_gt_one_T2 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hT : Tail x) (hg' : gdet (x ∘ pi24) < 0)
    (hσ : sigma542 F = 0) : 1 < s := by
  have C := tailCtx_of hdom hT
  obtain ⟨a, b, g, -, R⟩ := rel_of F C.ht C.hx3
  exact (tie_data F R hσ (n2u_pos F hg')).2.2

/-! ## (3) The Gamma_46 split -/

/-- `Gamma_46 <= 0` forces `be < 0` (so `-be > 0`, the L5 guard `hx4`). -/
theorem be_neg_of_gam {a b c be f1 : ℝ} (hb : 0 < b) (hf1 : 0 < f1) (hac : 0 < a + c - 1)
    (hG : b * f1 + (a + c - 1) * be ≤ 0) : be < 0 := by
  by_contra h; push Not at h
  nlinarith [mul_pos hb hf1, mul_nonneg hac.le h]

/-- `Gamma_46 >= 0` forces `c > 1` on T2 (I-R5c; needs `r > 1`, `a, p > 0`). -/
theorem c_gt_one_of_gam {a b c d e f s t : ℝ} (ha : 0 < a) (hf : 0 < f) (hac : 0 < a + c - 1)
    (hp : 0 < 1 + s*(a-1) + t*(d-1)) (hr : 1 < s*c + t*f)
    (hf1 : 0 < d*(s*c + t*f) - f*(1 + s*(a-1) + t*(d-1)))
    (h4 : 0 < (s*b + t*e)*(a+c-1) - b*((1 + s*(a-1) + t*(d-1)) + (s*c + t*f) - 1))
    (hd4 : 0 < a*(s*b + t*e) - b*(1 + s*(a-1) + t*(d-1)) -
      (a*(1-(s*c + t*f)) - (1 + s*(a-1) + t*(d-1))*(1-c)))
    (hσ : (s-1)*((e-1)*(a+c-1) - b*(d+f)) + t*((c-1)*(d+e-1) - f*(a+b)) = 0)
    (hG : 0 ≤ b * (d*(s*c + t*f) - f*(1 + s*(a-1) + t*(d-1))) +
      (a+c-1) * ((s*c + t*f)*(1-e) - f*(1-(s*b + t*e)))) : 1 < c := by
  have h := id_r5c a b c d e f s t
  simp only at h
  rw [hσ, mul_zero, zero_add] at h
  set p := 1 + s*(a-1) + t*(d-1)
  set r := s*c + t*f
  set q := s*b + t*e
  clear_value p q r
  by_contra hn; push Not at hn
  have hg8 : 0 < -(a*(1-r) - p*(1-c)) := by
    linarith only [mul_pos ha (sub_pos.2 hr), mul_nonneg hp.le (sub_nonneg.2 hn)]
  linarith only [h, mul_nonneg hg8.le hG, mul_nonneg (mul_nonneg hf1.le (sub_nonneg.2 hn)) h4.le,
    mul_pos hac (mul_pos hf hd4)]

/-! ## (4) The five raw L5 guards of S585 from `Gamma_46 < 0` (A291 3A via facet pairs) -/

section l5
variable {a b c d e f s t : ℝ}

/-- Lam2 in frame coordinates (`W (r - f) a2 = r d5 a1 + (-be) Lam2`, see `id_lam`). -/
def lam589 (a b c d e f s t : ℝ) : ℝ :=
  a*c*e*s + a*c*f*s + a*e*f*t + a*f^2*t - a*f - b*c*d*s + b*c*s - b*d*f*t + b*f*t - b*f - c^2*d*s +
    c^2*s - c*d*f*t + c*d - c*e*s + c*e - c*f*s + c*f*t - c - e*f*t - f^2*t + f

theorem id_lam :
    let p := 1 + s*(a-1) + t*(d-1); let q := s*b + t*e; let r := s*c + t*f
    let f1 := d*r - f*p; let be := r*(1-e) - f*(1-q); let g6 := p*(e-1) - d*(q-1)
    (q + r - 1) * (r - f) * ((c-1)*(d+e-1) - f*(a+b) + d + e + f - 1) =
      r * (f1 - g6) * (c*e - b*f) + (-be) * lam589 a b c d e f s t := by
  intro p q r f1 be g6; simp only [p, q, r, f1, be, g6, lam589]; ring

theorem id_g1 : c*s + f*t - f = (s*c + t*f) - f := by ring
theorem id_g4 : -b*f*s + c*e*s - c*s - f*t + f =
    -((s*c + t*f)*(1-e) - f*(1-(s*b + t*e))) := by ring
theorem id_g5 : (a*c*e*s - a*c*s - a*f*t + a*f - b*c*d*s - b*c*f*s - b*f*t + b*f + c^2*e*s - c^2*s - c*e*s - c*f*t + c*f + c*s + f*t - f) =
    -(b * (d*(s*c + t*f) - f*(1 + s*(a-1) + t*(d-1))) +
      (a+c-1) * ((s*c + t*f)*(1-e) - f*(1-(s*b + t*e)))) := by ring
theorem id_g3 : (a*c*e*s^2 - a*c*e*s - a*c*f*s*t - a*c*s^2 + a*c*s + a*e*f*s*t - a*f^2*t^2 + a*f^2*t - a*f*s*t + a*f*s + a*f*t - a*f - b*c*d*s^2 + b*c*d*s - b*c*f*s^2 - b*c*f*s*t + b*c*f*s - b*d*f*s*t - b*f^2*s*t - b*f^2*t^2 + b*f^2*t + b*f*s + b*f*t - b*f + c^2*d*s*t + c^2*e*s^2 + c^2*e*s*t - c^2*e*s - c^2*s^2 - c^2*s*t + c^2*s + c*d*f*t^2 - c*d*f*t - c*d*s*t + c*e*f*s*t + c*e*f*t^2 - c*e*f*t - c*e*s^2 - c*e*s*t + c*e*s - c*f*s*t + c*f*s - c*f*t^2 + 2*c*f*t - c*f + c*s^2 + c*s*t - c*s - d*f*t^2 + d*f*t - e*f*s*t - e*f*t^2 + e*f*t + f*s*t - f*s + f*t^2 - 2*f*t + f) =
    f * (a*(s*b + t*e) - b*(1 + s*(a-1) + t*(d-1)) -
      (a*(1-(s*c + t*f)) - (1 + s*(a-1) + t*(d-1))*(1-c))) +
    (s*c + t*f) * ((s-1)*((e-1)*(a+c-1) - b*(d+f)) + t*((c-1)*(d+e-1) - f*(a+b))) := by ring
theorem id_g2 : (a*e - e - b*d + b - b*f + c*e) * ((-a*c*f*s*t - a*f^2*t^2 + a*f^2*t - b*c*f*s^2 - b*c*f*s*t + b*c*f*s - b*f^2*s*t - b*f^2*t^2 + b*f^2*t + c^2*d*s*t + c^2*e*s^2 + c^2*e*s*t - c^2*e*s - c^2*s^2 - c^2*s*t + c^2*s + c*d*f*t^2 - c*d*f*t + c*e*f*s*t + c*e*f*t^2 - c*e*f*t - c*f*s*t + c*f*s - c*f*t^2 + 2*c*f*t - c*f)) =
    (c*e - b*f) * (f * (a*(s*b + t*e) - b*(1 + s*(a-1) + t*(d-1)) -
      (a*(1-(s*c + t*f)) - (1 + s*(a-1) + t*(d-1))*(1-c))) +
      (s*c + t*f) * ((s-1)*((e-1)*(a+c-1) - b*(d+f)) + t*((c-1)*(d+e-1) - f*(a+b)))) +
    ((s*c + t*f) - f) * ((c-1)*(d+e-1) - f*(a+b) + d + e + f - 1) *
      (a*e*t - b*d*t + b*s + b*t - b) := by ring

/-- **L5 guards on `Gamma_46 < 0`.**  The five raw guards `hx1..hx5` of
`S585.l5_of_not_rupert` follow from `sig = 0`, `Gamma_46 < 0`, `Lam2 >= 0` and Facts-type
positivity (`a1, a2, a6, d5, d4, f1 > 0`, `n81 > 0` = vertex 1 strictly below facet 8 (346)).
`hx5 = -Gamma_46`, so the strict guard is exactly `Gamma_46 < 0`. -/
theorem l5_guards (hb : 0 < b) (hf : 0 < f) (hr : 0 < s*c + t*f)
    (hW : 0 < (s*b + t*e) + (s*c + t*f) - 1) (hac : 0 < a + c - 1)
    (ha1 : 0 < c*e - b*f) (ha2 : 0 < (c-1)*(d+e-1) - f*(a+b) + d + e + f - 1)
    (ha6 : 0 < a*e - e - b*d + b - b*f + c*e)
    (hf1 : 0 < d*(s*c + t*f) - f*(1 + s*(a-1) + t*(d-1)))
    (hd5 : 0 < (d*(s*c + t*f) - f*(1 + s*(a-1) + t*(d-1))) -
      ((1 + s*(a-1) + t*(d-1))*(e-1) - d*((s*b + t*e)-1)))
    (hd4 : 0 < a*(s*b + t*e) - b*(1 + s*(a-1) + t*(d-1)) -
      (a*(1-(s*c + t*f)) - (1 + s*(a-1) + t*(d-1))*(1-c)))
    (hn81 : 0 < a*e*t - b*d*t + b*s + b*t - b) (hL : 0 ≤ lam589 a b c d e f s t)
    (hσ : (s-1)*((e-1)*(a+c-1) - b*(d+f)) + t*((c-1)*(d+e-1) - f*(a+b)) = 0)
    (hG : b * (d*(s*c + t*f) - f*(1 + s*(a-1) + t*(d-1))) +
      (a+c-1) * ((s*c + t*f)*(1-e) - f*(1-(s*b + t*e))) < 0) :
    0 < c*s + f*t - f ∧ 0 < (-a*c*f*s*t - a*f^2*t^2 + a*f^2*t - b*c*f*s^2 - b*c*f*s*t + b*c*f*s - b*f^2*s*t - b*f^2*t^2 + b*f^2*t + c^2*d*s*t + c^2*e*s^2 + c^2*e*s*t - c^2*e*s - c^2*s^2 - c^2*s*t + c^2*s + c*d*f*t^2 - c*d*f*t + c*e*f*s*t + c*e*f*t^2 - c*e*f*t - c*f*s*t + c*f*s - c*f*t^2 + 2*c*f*t - c*f) ∧ 0 < (a*c*e*s^2 - a*c*e*s - a*c*f*s*t - a*c*s^2 + a*c*s + a*e*f*s*t - a*f^2*t^2 + a*f^2*t - a*f*s*t + a*f*s + a*f*t - a*f - b*c*d*s^2 + b*c*d*s - b*c*f*s^2 - b*c*f*s*t + b*c*f*s - b*d*f*s*t - b*f^2*s*t - b*f^2*t^2 + b*f^2*t + b*f*s + b*f*t - b*f + c^2*d*s*t + c^2*e*s^2 + c^2*e*s*t - c^2*e*s - c^2*s^2 - c^2*s*t + c^2*s + c*d*f*t^2 - c*d*f*t - c*d*s*t + c*e*f*s*t + c*e*f*t^2 - c*e*f*t - c*e*s^2 - c*e*s*t + c*e*s - c*f*s*t + c*f*s - c*f*t^2 + 2*c*f*t - c*f + c*s^2 + c*s*t - c*s - d*f*t^2 + d*f*t - e*f*s*t - e*f*t^2 + e*f*t + f*s*t - f*s + f*t^2 - 2*f*t + f) ∧ 0 < -b*f*s + c*e*s - c*s - f*t + f ∧
      0 < (a*c*e*s - a*c*s - a*f*t + a*f - b*c*d*s - b*c*f*s - b*f*t + b*f + c^2*e*s - c^2*s - c*e*s - c*f*t + c*f + c*s + f*t - f) := by
  have hbe := be_neg_of_gam hb hf1 hac hG.le
  have hl := id_lam (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) (s := s) (t := t)
  simp only at hl
  have hrf : 0 < (s*c + t*f) - f := by
    have hprod : 0 < ((s*b + t*e) + (s*c + t*f) - 1) * ((s*c + t*f) - f) *
        ((c-1)*(d+e-1) - f*(a+b) + d + e + f - 1) := by
      rw [hl]
      exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hr hd5) ha1)
        (mul_nonneg (neg_nonneg.2 hbe.le) hL)
    exact pos_of_mul_pos_right (pos_of_mul_pos_left hprod ha2.le) hW.le
  refine ⟨by rw [id_g1]; exact hrf, ?_, ?_, ?_, ?_⟩
  · have h2 := id_g2 (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) (s := s) (t := t)
    rw [hσ, mul_zero, add_zero] at h2
    have : 0 < (a*e - e - b*d + b - b*f + c*e) * (-a*c*f*s*t - a*f^2*t^2 + a*f^2*t - b*c*f*s^2 - b*c*f*s*t + b*c*f*s - b*f^2*s*t - b*f^2*t^2 + b*f^2*t + c^2*d*s*t + c^2*e*s^2 + c^2*e*s*t - c^2*e*s - c^2*s^2 - c^2*s*t + c^2*s + c*d*f*t^2 - c*d*f*t + c*e*f*s*t + c*e*f*t^2 - c*e*f*t - c*f*s*t + c*f*s - c*f*t^2 + 2*c*f*t - c*f) := by
      rw [h2]; exact add_pos (mul_pos ha1 (mul_pos hf hd4)) (mul_pos (mul_pos hrf ha2) hn81)
    exact pos_of_mul_pos_right this ha6.le
  · rw [id_g3, hσ, mul_zero, add_zero]; exact mul_pos hf hd4
  · rw [id_g4]; exact neg_pos.2 hbe
  · rw [id_g5]; exact neg_pos.2 hG

end l5

/-! ## (5) Gap -/

/-- `OffBandETieLow` with the derived `1 < s` as an extra hypothesis. -/
def OffBandETieLowS1 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → sigma542 F = 0 → F.f 4 (x 5) ≤ F.f 4 (x 2) →
      ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ((⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∨
        (⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
        (⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧
          ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫)) → 1 < s →
      IsRupert (univ.image x)

theorem offBandETieLow_of_s1 (h : OffBandETieLowS1) : OffBandTies.OffBandETieLow := by
  intro x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat
  exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat (s_gt_one_T2 hdom hT hg' hσ)

end Minimality.OffBandT2Guards
