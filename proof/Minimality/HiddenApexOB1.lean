module

public import Mathlib

@[expose] public section

/-! Lemma HA (hidden apex), OB1 frame.  Frame: x1 = 0, other three frame vertices x0, x2, x6 = e0, e1, e2
(coordinates y in R^3), Gram matrix G = [[a,p,q],[p,b,r],[q,r,c]] with off-diagonals p q r <= 0 and G PD.
Norm of coordinates y: qf y = y^T G y. -/
namespace HiddenApexOB1

/-- the quadratic form y^T G y -/
def qf (a b c p q r y0 y1 y2 : ℝ) : ℝ :=
  a*y0^2 + b*y1^2 + c*y2^2 + 2*p*y0*y1 + 2*q*y0*y2 + 2*r*y1*y2

def det (a b c p q r : ℝ) : ℝ := a*b*c + 2*p*q*r - a*r^2 - b*q^2 - c*p^2

/-- adj(G) 1 : lam0, lam1, lam2 (row sums of the adjugate) -/
def lam0 (a b c p q r : ℝ) : ℝ := (b*c - r^2) + (q*r - p*c) + (p*r - q*b)
def lam1 (a b c p q r : ℝ) : ℝ := (q*r - p*c) + (a*c - q^2) + (p*q - a*r)
def lam2 (a b c p q r : ℝ) : ℝ := (p*r - q*b) + (p*q - a*r) + (a*b - p^2)
def SHA (a b c p q r : ℝ) : ℝ := lam0 a b c p q r + lam1 a b c p q r + lam2 a b c p q r

/-- Gram determinant of (e1-e0, e2-e0) = 4 area(026)^2 -/
def gram2 (a b c p q r : ℝ) : ℝ := (a+b-2*p)*(a+c-2*q) - (a - p - q + r)^2

structure OB1 (a b c p q r : ℝ) : Prop where
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hA : 0 < b*c - r^2
  hB : 0 < a*c - q^2
  hC : 0 < a*b - p^2
  hd : 0 < det a b c p q r
  hp : p ≤ 0
  hq : q ≤ 0
  hr : r ≤ 0

variable {a b c p q r : ℝ}

/-- HA-A, nonnegativity of the weights -/
theorem lam_nonneg (h : OB1 a b c p q r) :
    0 ≤ lam0 a b c p q r ∧ 0 ≤ lam1 a b c p q r ∧ 0 ≤ lam2 a b c p q r := by
  obtain ⟨ha, hb, hc, hA, hB, hC, hd, hp, hq, hr⟩ := h
  unfold lam0 lam1 lam2
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg_of_nonpos_of_nonpos hq hr,
    mul_nonneg_of_nonpos_of_nonpos hp hr, mul_nonneg_of_nonpos_of_nonpos hp hq,
    mul_nonneg ha.le (neg_nonneg.2 hr),
    mul_nonneg hb.le (neg_nonneg.2 hq), mul_nonneg hc.le (neg_nonneg.2 hp),
    mul_nonneg ha.le (neg_nonneg.2 hr), mul_nonneg hb.le (neg_nonneg.2 hq)]

/-- G lam = det * 1 -/
theorem G_lam :
    a*lam0 a b c p q r + p*lam1 a b c p q r + q*lam2 a b c p q r = det a b c p q r ∧
    p*lam0 a b c p q r + b*lam1 a b c p q r + r*lam2 a b c p q r = det a b c p q r ∧
    q*lam0 a b c p q r + r*lam1 a b c p q r + c*lam2 a b c p q r = det a b c p q r := by
  unfold lam0 lam1 lam2 det
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- lam^T G lam = det * s -/
theorem qf_lam :
    qf a b c p q r (lam0 a b c p q r) (lam1 a b c p q r) (lam2 a b c p q r)
      = det a b c p q r * SHA a b c p q r := by
  obtain ⟨h0, h1, h2⟩ := G_lam (a:=a) (b:=b) (c:=c) (p:=p) (q:=q) (r:=r)
  unfold qf SHA
  linear_combination (lam0 a b c p q r) * h0 + (lam1 a b c p q r) * h1 + (lam2 a b c p q r) * h2

/-- s = 4 area(026)^2 -/
theorem S_eq_gram2 : SHA a b c p q r = gram2 a b c p q r := by
  unfold SHA lam0 lam1 lam2 gram2; ring

/-- the minor decomposition of s -/
theorem S_eq_minors : SHA a b c p q r =
    (a*b-p^2) + (a*c-q^2) + (b*c-r^2) +
      2*((q*r - p*c) + (p*r - q*b) + (p*q - a*r)) := by
  unfold SHA lam0 lam1 lam2; ring

theorem S_ge (h : OB1 a b c p q r) :
    b*c - r^2 ≤ SHA a b c p q r ∧ a*c - q^2 ≤ SHA a b c p q r ∧ a*b - p^2 ≤ SHA a b c p q r := by
  obtain ⟨ha, hb, hc, hA, hB, hC, hd, hp, hq, hr⟩ := h
  rw [S_eq_minors]
  have e1 : 0 ≤ q*r - p*c := by nlinarith [mul_nonneg_of_nonpos_of_nonpos hq hr, mul_nonneg hc.le (neg_nonneg.2 hp)]
  have e2 : 0 ≤ p*r - q*b := by nlinarith [mul_nonneg_of_nonpos_of_nonpos hp hr, mul_nonneg hb.le (neg_nonneg.2 hq)]
  have e3 : 0 ≤ p*q - a*r := by nlinarith [mul_nonneg_of_nonpos_of_nonpos hp hq, mul_nonneg ha.le (neg_nonneg.2 hr)]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem S_pos (h : OB1 a b c p q r) : 0 < SHA a b c p q r := by
  have := (S_ge h).1; linarith [h.hA]

/-- HA-A: f = lam / s has weights >= 0 summing to 1, G f is constant (= det/s), so f is the G-orthogonal
projection of x1 = 0 onto the plane; and |f|_G^2 = det / s = h1^2. -/
theorem HA_A (h : OB1 a b c p q r) :
    let s := SHA a b c p q r
    let f0 := lam0 a b c p q r / s
    let f1 := lam1 a b c p q r / s
    let f2 := lam2 a b c p q r / s
    (0 ≤ f0 ∧ 0 ≤ f1 ∧ 0 ≤ f2) ∧ f0 + f1 + f2 = 1 ∧
    (a*f0 + p*f1 + q*f2 = det a b c p q r / s ∧ p*f0 + b*f1 + r*f2 = det a b c p q r / s ∧
      q*f0 + r*f1 + c*f2 = det a b c p q r / s) ∧
    qf a b c p q r f0 f1 f2 = det a b c p q r / s := by
  intro s f0 f1 f2
  have hs : 0 < s := S_pos h
  obtain ⟨n0, n1, n2⟩ := lam_nonneg h
  obtain ⟨g0, g1, g2⟩ := G_lam (a:=a) (b:=b) (c:=c) (p:=p) (q:=q) (r:=r)
  have hq := qf_lam (a:=a) (b:=b) (c:=c) (p:=p) (q:=q) (r:=r)
  refine ⟨⟨div_nonneg n0 hs.le, div_nonneg n1 hs.le, div_nonneg n2 hs.le⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [f0, f1, f2, ← add_div]; exact div_self hs.ne'
  · simp only [f0, f1, f2]; field_simp; linarith
  · simp only [f0, f1, f2]; field_simp; linarith
  · simp only [f0, f1, f2]; field_simp; linarith
  · simp only [f0, f1, f2]
    unfold qf at hq ⊢
    field_simp
    nlinarith [hq]

/-- 2x2 core -/
theorem form2 {b c r X Y : ℝ} (hc : 0 < c) (hA : 0 < b*c - r^2) :
    0 ≤ c*X^2 - 2*r*X*Y + b*Y^2 := by
  have h : 0 ≤ c * (c*X^2 - 2*r*X*Y + b*Y^2) := by
    nlinarith [sq_nonneg (c*X - r*Y), mul_nonneg hA.le (sq_nonneg Y)]
  exact nonneg_of_mul_nonneg_right h hc

/-- Cauchy-Schwarz in the k = 0 slot -/
theorem cs0 (hc : 0 < c) (hA : 0 < b*c - r^2) (y0 y1 y2 : ℝ) :
    det a b c p q r * y0^2 ≤ (b*c - r^2) * qf a b c p q r y0 y1 y2 := by
  have := form2 (b:=b) (c:=c) (r:=r) (X := b*y1 + r*y2 + p*y0) (Y := r*y1 + c*y2 + q*y0) hc hA
  unfold qf det
  nlinarith [this]

/-- HA-C: for every y, h1^2 y_k^2 <= |y|_G^2, k = 0,1,2, where h1^2 = det/s. -/
theorem HA_C (h : OB1 a b c p q r) (y0 y1 y2 : ℝ) :
    det a b c p q r / SHA a b c p q r * y0^2 ≤ qf a b c p q r y0 y1 y2 ∧
    det a b c p q r / SHA a b c p q r * y1^2 ≤ qf a b c p q r y0 y1 y2 ∧
    det a b c p q r / SHA a b c p q r * y2^2 ≤ qf a b c p q r y0 y1 y2 := by
  have hs := S_pos h
  obtain ⟨sA, sB, sC⟩ := S_ge h
  have hq : 0 ≤ qf a b c p q r y0 y1 y2 := by
    have := cs0 (a:=a) (b:=b) (c:=c) (p:=p) (q:=q) (r:=r) h.hc h.hA y0 y1 y2
    have h0 : 0 ≤ det a b c p q r * y0^2 := mul_nonneg h.hd.le (sq_nonneg _)
    by_contra hn
    push Not at hn
    nlinarith [h.hA]
  have c0 := cs0 (a:=a) (b:=b) (c:=c) (p:=p) (q:=q) (r:=r) h.hc h.hA y0 y1 y2
  have c1 := cs0 (a:=b) (b:=a) (c:=c) (p:=p) (q:=r) (r:=q) h.hc h.hB y1 y0 y2
  have c2 := cs0 (a:=c) (b:=a) (c:=b) (p:=q) (q:=r) (r:=p) h.hb h.hC y2 y0 y1
  have e1 : det b a c p r q = det a b c p q r := by unfold det; ring
  have e2 : det c a b q r p = det a b c p q r := by unfold det; ring
  have f1 : qf b a c p r q y1 y0 y2 = qf a b c p q r y0 y1 y2 := by unfold qf; ring
  have f2 : qf c a b q r p y2 y0 y1 = qf a b c p q r y0 y1 y2 := by unfold qf; ring
  rw [e1, f1] at c1
  rw [e2, f2] at c2
  have key : ∀ (m y : ℝ), 0 < m → m ≤ SHA a b c p q r → det a b c p q r * y^2 ≤ m * qf a b c p q r y0 y1 y2 →
      det a b c p q r / SHA a b c p q r * y^2 ≤ qf a b c p q r y0 y1 y2 := by
    intro m y hm hms hmy
    rw [div_mul_eq_mul_div, div_le_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_right hms hq]
  exact ⟨key _ _ h.hA sA c0, key _ _ h.hB sB c1, key _ _ h.hC sC c2⟩

/-- h1 = G-height of x1 over plane 026 -/
noncomputable def h1 (a b c p q r : ℝ) : ℝ := Real.sqrt (det a b c p q r / SHA a b c p q r)

/-- HA-C, norm form: h1 * |y_k| <= |y|_G, so h1 * T <= diam for T the sup norm of far coordinates. -/
theorem h1_mul_abs_le (h : OB1 a b c p q r) (y0 y1 y2 : ℝ) :
    h1 a b c p q r * |y0| ≤ Real.sqrt (qf a b c p q r y0 y1 y2) ∧
    h1 a b c p q r * |y1| ≤ Real.sqrt (qf a b c p q r y0 y1 y2) ∧
    h1 a b c p q r * |y2| ≤ Real.sqrt (qf a b c p q r y0 y1 y2) := by
  obtain ⟨c0, c1, c2⟩ := HA_C h y0 y1 y2
  have hd : 0 ≤ det a b c p q r / SHA a b c p q r := div_nonneg h.hd.le (S_pos h).le
  have go : ∀ y : ℝ, det a b c p q r / SHA a b c p q r * y^2 ≤ qf a b c p q r y0 y1 y2 →
      h1 a b c p q r * |y| ≤ Real.sqrt (qf a b c p q r y0 y1 y2) := by
    intro y hy
    unfold h1
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hd]
    exact Real.sqrt_le_sqrt hy
  exact ⟨go _ c0, go _ c1, go _ c2⟩

/-- HA-B: dist(x1, conv(V \ x1)) <= h1: x1 = 0 and f in conv{e0,e1,e2}, |f|_G = h1. -/
theorem HA_B (h : OB1 a b c p q r) :
    ∃ f0 f1 f2 : ℝ, 0 ≤ f0 ∧ 0 ≤ f1 ∧ 0 ≤ f2 ∧ f0 + f1 + f2 = 1 ∧
      Real.sqrt (qf a b c p q r f0 f1 f2) = h1 a b c p q r := by
  obtain ⟨⟨n0, n1, n2⟩, hs, -, hq⟩ := HA_A h
  exact ⟨_, _, _, n0, n1, n2, hs, by rw [hq]; rfl⟩

/-- h1 <= each frame vertex height: h1^2 <= det / M_k (s >= M_k). -/
theorem h1_sq_le (h : OB1 a b c p q r) :
    h1 a b c p q r ^ 2 ≤ det a b c p q r / (b*c - r^2) := by
  unfold h1
  rw [Real.sq_sqrt (div_nonneg h.hd.le (S_pos h).le)]
  exact div_le_div_of_nonneg_left h.hd.le h.hA (S_ge h).1

/-- Satisfiability: a concrete OB1 metric (a=b=c=2, p=-1, q=-1/2, r=-1), and conclusions. -/
theorem OB1_example : OB1 (2:ℝ) 2 2 (-1) (-1/2) (-1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [det]

example : h1 (2:ℝ) 2 2 (-1) (-1/2) (-1) * |(3:ℝ)| ≤ Real.sqrt (qf 2 2 2 (-1) (-1/2) (-1) 3 1 0) :=
  (h1_mul_abs_le OB1_example 3 1 0).1

end HiddenApexOB1
