module

public import Duopyramid.DuopyramidEdgeOn

/-! A rank-one correction to the energy test for the 1:2:1 probe. -/

@[expose] public section
namespace TriangularDuopyramid.Rank

open Nuclear EdgeOn

private theorem norm (u h : Scores) (s t : ℝ) :
    energy (s • u + t • h) = s^2*energy u + 2*s*t*dot u h + t^2*energy h := by
  simp only [energy,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem pos (x : Scores) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem project (u h : Scores) (hh : energy h = 1) :
    dot u h ^ 2 ≤ energy u := by
  have e := pos ((1 : ℝ) • u + (-dot u h) • h)
  rw [norm,hh] at e
  linarith

private theorem linear (u v h : Scores) (s t : ℝ) :
    dot (s • u + t • v) h = s*dot u h + t*dot v h := by
  simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem column (x u h : Scores) (hh : energy h = 1)
    {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    2*q*r*dot u x ≤ q*energy x + q*r^2*energy u +
      (q-r)*(q*r*dot u h ^ 2 - dot x h ^ 2) := by
  have e := project ((-r) • u + (1 : ℝ) • x) h hh
  rw [linear,norm] at e
  linarith only [mul_le_mul_of_nonneg_left e hq.le,
    mul_nonneg hr.le (sq_nonneg (dot x h - q*dot u h))]

/-- The scores include the factor √6. The positive witness weights
are rescaled to sum to four. The unit direction h need not be balanced. -/
theorem dual {U : Columns} (hu : Probe U) (x y z h : Scores)
    (hh : energy h = 1) {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (order : r ≤ q) (total : p+q+r = 4)
    (test : 4*q*r*energy y + p*q*(energy x + energy z) -
      p*(q-r)*(dot x h ^ 2 + dot z h ^ 2) ≤ 24*p*q*r) :
    dot (U 0) x + 2*dot (U 1) y + dot (U 2) z ≤ 24 := by
  have unit (i) : energy (U i) = 6 := by simpa [energy,sq] using hu.2 i i
  have orth : dot (U 0) (U 2) = 0 := by simpa [dot] using hu.2 0 2
  have bessel : dot (U 0) h ^ 2 + dot (U 2) h ^ 2 ≤ 6 := by
    have e := project (dot (U 0) h • U 0 + dot (U 2) h • U 2) h hh
    rw [linear,norm,orth,unit,unit] at e
    by_contra! bad
    linarith only [e,mul_pos (sub_pos.mpr bad)
      (show 0 < dot (U 0) h ^ 2 + dot (U 2) h ^ 2 by linarith)]
  have ey := pos ((-p) • U 1 + (2 : ℝ) • y)
  rw [norm,unit] at ey
  have ex := column x (U 0) h hh hq hr
  have ez := column z (U 2) h hh hq hr
  rw [unit] at ex ez
  apply le_of_mul_le_mul_left _ (show 0 < 2*p*q*r by positivity)
  linarith only [test, mul_le_mul_of_nonneg_left (add_le_add ex ez) hp.le,
    mul_nonneg (mul_pos hq hr).le ey,
    mul_le_mul_of_nonneg_left bessel
      (mul_nonneg (show 0 ≤ p*q*r by positivity) (sub_nonneg.mpr order)),
    congrArg (fun t : ℝ => 6*p*q*r*t) total]

/-- Clear both the witness length and the weight normalization. This
is the form to check coefficientwise after clearing the screen scale. -/
theorem cleared {U : Columns} (hu : Probe U) (x y z h : Scores)
    (hh : 0 < energy h) {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (order : r ≤ q)
    (test : (p+q+r) * (4*q*r*energy y*energy h +
      p*q*(energy x + energy z)*energy h -
      p*(q-r)*(dot x h ^ 2 + dot z h ^ 2)) ≤ 96*p*q*r*energy h) :
    dot (U 0) x + 2*dot (U 1) y + dot (U 2) z ≤ 24 := by
  let s := Real.sqrt (energy h)
  have hs : 0 < s := Real.sqrt_pos.2 hh
  have sq : s^2 = energy h := Real.sq_sqrt hh.le
  have unit : energy (s⁻¹ • h) = 1 := by
    have e := norm h h s⁻¹ 0
    simp only [zero_smul,add_zero, mul_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow] at e
    rw [e, ← sq]
    field_simp
  have scale (a : Scores) : dot a (s⁻¹ • h) = s⁻¹ * dot a h := by
    simp only [dot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have ht : 0 < p+q+r := by positivity
  apply dual hu x y z _ unit (p := 4*p/(p+q+r)) (q := 4*q/(p+q+r))
    (r := 4*r/(p+q+r)) (by positivity) (by positivity) (by positivity)
    (div_le_div_of_nonneg_right (by linarith) ht.le) (by field_simp)
  rw [scale,scale]
  rw [← sq] at test
  field_simp
  linarith only [test]

/-- The two quadratic forms for shifted lifts differ only in a,b.
Their eigenvalues are a off h and a+b along the unit vector h. -/
noncomputable def form (h : Scores) (a b : ℝ) (v : Scores) :=
  a*energy v + b*dot v h ^ 2

theorem form_nonneg {h : Scores} (hh : energy h = 1) {a b : ℝ}
    (ha : 0 ≤ a) (hab : 0 ≤ a+b) (v : Scores) : 0 ≤ form h a b v := by
  unfold form
  linarith only [mul_le_mul_of_nonneg_left (project v h hh) ha,
    mul_nonneg hab (sq_nonneg (dot v h))]

/-- Checking a fixed witness on corners suffices by repeated interpolation. -/
theorem form_mix {h : Scores} (hh : energy h = 1) {a b : ℝ}
    (ha : 0 ≤ a) (hab : 0 ≤ a+b) (u v : Scores) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    form h a b (t • u + (1-t) • v) ≤
      t*form h a b u + (1-t)*form h a b v := by
  have e := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'))
    (form_nonneg hh ha hab ((1 : ℝ) • u + (-1 : ℝ) • v))
  unfold form at e ⊢
  rw [norm,linear] at e ⊢
  linarith only [e]

/-- In coordinates adapted to the view, the full shifted matrix has
columns x,y,z,u. The shifted A block has columns y,v. The shifts only
affect u and v. Both terms they contribute are nonnegative. -/
theorem shifted {U : Columns} (hu : Probe U) (x y z u v h : Scores)
    (hh : energy h = 1) {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (order : r ≤ q) (cap : p ≤ 4*r) (total : p+q+r = 4)
    (test :
      form h (p*q) (-p*(q-r)) x + form h (p*q) (-p*(q-r)) y +
      form h (p*q) (-p*(q-r)) z + form h (p*q) (-p*(q-r)) u +
      form h (q*(4*r-p)) (p*(q-r)) y + form h (q*(4*r-p)) (p*(q-r)) v
        ≤ 24*p*q*r) :
    dot (U 0) x + 2*dot (U 1) y + dot (U 2) z ≤ 24 := by
  have a := form_nonneg hh (mul_pos hp hq).le
    (show 0 ≤ p*q + -p*(q-r) by linarith only [mul_pos hp hr]) u
  have b := form_nonneg hh (mul_nonneg hq.le (sub_nonneg.mpr cap))
    (add_nonneg (mul_nonneg hq.le (sub_nonneg.mpr cap))
      (mul_nonneg hp.le (sub_nonneg.mpr order))) v
  apply dual hu x y z h hh hp hq hr order total
  unfold form at a b test
  linarith only [a,b,test]

end TriangularDuopyramid.Rank
