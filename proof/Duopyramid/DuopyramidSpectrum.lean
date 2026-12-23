module

public import Duopyramid.DuopyramidNuclear

/-! Polynomial sufficient conditions for the 1:2:1 nuclear bound. -/

@[expose] public section
namespace TriangularDuopyramid.Nuclear

/-- a,b,c are the singular values after weighting and dividing by √6.
The sign conditions are stated without any square roots. -/
theorem gram_bound {a b c T B D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (tr : T = a^2+b^2+c^2) (pairs : B = a^2*b^2+b^2*c^2+c^2*a^2)
    (prod : D = (a*b*c)^2) (s : 0 ≤ 16-T)
    (r : 0 ≤ (16-T)^2-4*B) (p : 1024*D ≤ ((16-T)^2-4*B)^2) :
    a+b+c ≤ 4 := by
  have h : 32*a*b*c ≤ (16-T)^2-4*B := by
    rw [prod] at p
    by_contra! bad
    linarith only [p,mul_pos (sub_pos.mpr bad)
      (show 0 < 32*a*b*c + ((16-T)^2-4*B) by linarith only [r,bad])]
  rw [tr,pairs] at h
  rw [tr] at s
  by_contra! bad
  have aux (x y z : ℝ) (hy : 0 ≤ y) (hz : 0 ≤ z)
      (cap : x^2+y^2+z^2 ≤ 16) (big : 4 < x+y+z) : 0 < 4-x+y+z := by
    by_contra! no
    have hx : 4 ≤ x := by linarith
    nlinarith
  have f := mul_neg_of_neg_of_pos (sub_neg.mpr bad)
    (mul_pos (aux a b c hb hc (by linarith) bad)
      (mul_pos (aux b c a hc ha (by linarith) (by linarith))
        (aux c a b ha hb (by linarith) (by linarith))))
  linarith only [h,f]

/-- The three integer polynomial tests used in nuclear.cc. The elementary
symmetric functions of the squared singular values have denominators
N, N² and N³ respectively. -/
theorem cleared_bound {a b c N A B D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hn : 0 < N)
    (tr : A = N*(a^2+b^2+c^2))
    (pairs : B = N^2*(a^2*b^2+b^2*c^2+c^2*a^2))
    (prod : D = N^3*(a*b*c)^2)
    (s : 0 ≤ 16*N-A) (r : 0 ≤ (16*N-A)^2-4*B)
    (p : 0 ≤ ((16*N-A)^2-4*B)^2-1024*N*D) : a+b+c ≤ 4 := by
  subst A B D
  apply gram_bound ha hb hc rfl rfl rfl
  · apply le_of_mul_le_mul_left _ hn
    linarith only [s]
  · apply le_of_mul_le_mul_left _ (pow_pos hn 2)
    linarith only [r]
  · apply le_of_mul_le_mul_left _ (pow_pos hn 4)
    linarith only [p]

/-- A rational tangent at v/q avoids squaring R. Here C is the product
of squared singular values multiplied by N², not N³. -/
theorem tangent_bound {a b c N A B C v q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hn : 0 < N) (hv : 0 < v) (hq : 0 < q)
    (tr : A = N*(a^2+b^2+c^2))
    (pairs : B = N^2*(a^2*b^2+b^2*c^2+c^2*a^2))
    (prod : C = N^2*(a*b*c)^2)
    (s : 0 ≤ 16*N-A)
    (p : 16*(q^2*C+v^2*N^2) ≤ q*v*((16*N-A)^2-4*B)) : a+b+c ≤ 4 := by
  have h : 32*N^2*(a*b*c) ≤ (16*N-A)^2-4*B := by
    apply le_of_mul_le_mul_left _ (mul_pos hq hv)
    rw [prod] at p
    linarith only [p, sq_nonneg (N*(q*(a*b*c)-v))]
  have low : 0 ≤ 32*N^2*(a*b*c) := by positivity
  apply cleared_bound ha hb hc hn tr pairs rfl s (low.trans h)
  linarith only [pow_le_pow_left₀ low h 2]

/-- x and z are the ordinary column lengths, y the transverse length.
The witness w can be chosen separately on each simplex. -/
theorem column_bound {x y z w : ℝ} (hw : 0 < w)
    (test : (2+w)*(w*(x^2+z^2)+4*y^2) ≤ 16*w) :
    x+2*y+z ≤ 4 := by
  by_contra! bad
  have h : 16 < (x+2*y+z)^2 := by nlinarith
  linarith only [test, mul_lt_mul_of_pos_left h hw,
    mul_nonneg hw.le (sq_nonneg (x-z)), sq_nonneg (w*x-2*y),
    sq_nonneg (w*z-2*y)]

open scoped RealInnerProductSpace Matrix

/-- The remaining geometric hypothesis, in the dual formulation. The
screen frame can depend on the outer rotation. -/
theorem isNypert_of_certificates
    (cert : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 3),
        (∀ k l, ⟪x k,x l⟫ = if k = l then 1 else 0) ∧
        Certificate (fun k => scoresOf R (x k)) ![1,2,1]) : IsNypert := by
  apply isNypert_of_momentBound
  intro R hr s t p hc
  obtain ⟨x,hx,h⟩ := cert R hr
  exact bound hr x hx ![1,2,1] (by norm_num [Fin.sum_univ_three]) h hc

end TriangularDuopyramid.Nuclear
