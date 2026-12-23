module

public import Duopyramid.DuopyramidScore

/-!
# Estimates for the two-tip argument

See DuopyramidTips.md for the geometric hypotheses and their application.
-/

@[expose] public section

namespace TriangularDuopyramid.Tips

open scoped RealInnerProductSpace
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- An integer difference cannot survive rounding with total error below one. -/
theorem common_sum {i j : ℤ} {T e f : ℝ} (hi : |(i:ℝ)-T| ≤ e)
    (hj : |(j:ℝ)-T| ≤ f) (budget : e+f < 1) : i = j := by
  have h : (i:ℝ) < j + 1 := by linarith [abs_le.mp hi,abs_le.mp hj]
  have k : (j:ℝ) < i + 1 := by linarith [abs_le.mp hi,abs_le.mp hj]
  have h' : i < j + 1 := by exact_mod_cast h
  have k' : j < i + 1 := by exact_mod_cast k
  omega

/-- If the total error E reaches one, replacing the errors by half
integers yields an impossible squared energy n + 1/2. -/
theorem rounding_budget {E F Q change : ℝ} (n : ℤ)
    (cost : F < 3.002) (energy : 2 < Q)
    (err : E ≤ F-Q) (distance : change ≤ 2*(F-Q-E))
    (half : 1 ≤ E → |Q - ((n:ℝ)+1/2)| ≤ 2*change) : E < 1 := by
  by_contra! h
  rcases lt_or_ge n 2 with hn|hn
  · have hn' : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    linarith [abs_le.mp (half h)]
  · have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith [abs_le.mp (half h)]

theorem tip_error {a L : ℝ} (energy : 1.5*a < L/2)
    (cost : 1.5*L < 1.002+a/2)
    (packed : L < 0.752 → 2*a-a^2 < 0.25 + 0.252^2) : a < 0.18 := by
  have ha : a < 0.251 := by linarith
  have e := packed (by linarith)
  by_contra! h
  linarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2-0.18-a by linarith)]

/-- A split between the triples forces each triple to spend part of L.
The last hypothesis bounds the small squares after removing that part. -/
theorem no_split {a L H : ℝ} (ha : 0 ≤ a) (small : a < 0.18) (hh : 0 ≤ H)
    (cost : 1.5*L < 1.002+a/2) (energy : 2*H^2/3 < L/2-1.5*a)
    (split : 4-2*H^2-2*H*a-2*a^2 < 3.002)
    (refined : L < 0.669 → 0.288 ≤ 1-a-H → 2*H^2/3 < 0.381*L) : False := by
  have ub : H^2 < 0.501-2*a := by linarith
  have h : H < 0.71 := by nlinarith
  have p := mul_le_mul_of_nonneg_right h.le ha
  have q := mul_le_mul_of_nonneg_right small.le ha
  have low : 0.998-1.78*a < 2*H^2 := by linarith
  have tiny : a < 0.002 := by linarith
  have l : L < 0.669 := by linarith
  linarith [refined l (by linarith)]

theorem tip_mass {a Z D : ℝ} (small : a < 0.18) (ha : 0 ≤ a)
    (deficit : 1.49*Z ≤ D)
    (loss : 2*a-a^2 < 0.501*(a+2*Z)+0.0004*Z) : a < 0.53*D := by
  linarith [mul_le_mul_of_nonneg_right small.le ha]

theorem base_sum {D M : ℝ} (hm : 0 ≤ M)
    (budget : D+2*M^2/3 < 0.034 + min 1 ((M+0.183)^2))
    (rounding : D < 0.60 → M ≤ 1.2*D ∨ Real.sqrt 3 ≤ M+1.2*D) :
    D < 0.60 ∧ M ≤ 1.2*D := by
  have cap := budget.trans_le (add_le_add le_rfl (min_le_left _ _))
  have d : D < 0.60 := by
    rcases le_total M 0.817 with h|h
    · have p := budget.trans_le (add_le_add le_rfl (min_le_right _ _))
      nlinarith [mul_le_mul_of_nonneg_right h hm]
    · nlinarith
  refine ⟨d,(rounding d).resolve_right (fun bad => ?_)⟩
  have h : 1.73-1.2*D ≤ M := by
    have h3 : 1.73 ≤ Real.sqrt 3 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    linarith
  have p := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ M+(1.73-1.2*D) by linarith)
  linarith [sq_nonneg (D-0.6)]

/-- The vector identity uses the shared horizontal sum S. -/
theorem middle_bound (S O u v : E2) :
    ‖O+u‖^2 + ‖O+v‖^2 + ‖S-2 • O-u-v‖^2 - 6*‖O‖^2 - 2*‖S‖^2/3 ≤
    ‖S‖^2/3 + 2*(‖u‖+‖v‖)^2 + 2*‖S‖*(‖u‖+‖v‖) +
    6*‖O‖*(‖u‖+‖v‖) + 4*‖O‖*‖S‖ := by
  have dot (x y : E2) := abs_le.mp (abs_real_inner_le_norm x y)
  rw [two_smul]
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_sub_left,
    inner_add_right,inner_sub_right,real_inner_comm u O,real_inner_comm v O,
    real_inner_comm S O,real_inner_comm u S,real_inner_comm v S,real_inner_comm v u]
  simp only [real_inner_self_eq_norm_sq]
  linarith only [(dot u O).2,(dot v O).2,(dot S O).1,(dot u S).1,(dot v S).1,(dot v u).2,
    mul_nonneg (norm_nonneg u) (norm_nonneg v)]

theorem no_gain {D M U r : ℝ} (hd : 0 ≤ D) (hm : 0 ≤ M) (hu : 0 ≤ U)
    (d : D < 0.60) (m : M ≤ 1.2*D) (u : U < 0.182) (v : U ≤ 0.536*D)
    (hr : r ≤ 0.0001)
    (gain : D < M^2/3+2*U^2+2*M*U+6*r*U+4*r*M) : False := by
  have w : M ≤ 0.72 := by linarith
  linarith only [gain,hd,m,v,mul_le_mul_of_nonneg_right w hm,
    mul_le_mul_of_nonneg_right u.le hu,mul_le_mul_of_nonneg_left u.le hm,
    mul_le_mul_of_nonneg_right hr hu,mul_le_mul_of_nonneg_right hr hm]

/-- Once the tip rows are in one triple, the common horizontal sum
determines its last point. D is the total base deficit. -/
theorem no_pair (S O u v middle : E2) {D a Z : ℝ}
    (common : (O+u)+(O+v)+middle = S)
    (small : a < 0.18) (ha : 0 ≤ a)
    (offset : ‖O‖ ≤ 0.0001) (near : ‖u‖+‖v‖ ≤ 1.01*a)
    (radius : ‖middle‖ ≤ 1)
    (deficit : 1.49*Z ≤ D)
    (loss : 2*a-a^2 < 0.501*(a+2*Z)+0.0004*Z)
    (rounding : D < 0.60 → ‖S‖ ≤ 1.2*D ∨ Real.sqrt 3 ≤ ‖S‖+1.2*D)
    (energy : D+6*‖O‖^2+2*‖S‖^2/3 < ‖O+u‖^2+‖O+v‖^2+‖middle‖^2) : False := by
  have aD := tip_mass small ha deficit loss
  have hd : 0 ≤ D := by linarith
  have eq : middle = S-2 • O-u-v := by rw [← common,two_smul]; abel
  have tip : ‖O+u‖^2+‖O+v‖^2 < 0.034 := by
    have h : ‖O+u‖+‖O+v‖ ≤ 0.183 := by
      linarith only [small,near,offset,norm_add_le O u,norm_add_le O v]
    nlinarith only [h,norm_nonneg (O+u),norm_nonneg (O+v),
      mul_nonneg (norm_nonneg (O+u)) (norm_nonneg (O+v))]
  have y : ‖middle‖ ≤ ‖S‖+0.183 := by
    rw [eq,two_smul]
    exact (norm_sub_le _ _).trans (by
      linarith only [norm_sub_le (S-(O+O)) u,norm_sub_le S (O+O),
        norm_add_le O O,small,near,offset])
  have budget : D+2*‖S‖^2/3 < 0.034 + min 1 ((‖S‖+0.183)^2) := by
    have h : ‖middle‖^2 ≤ min 1 ((‖S‖+0.183)^2) := by
      apply le_min <;> nlinarith only [norm_nonneg middle,radius,y]
    linarith only [h,energy,tip,sq_nonneg ‖O‖]
  obtain ⟨d,m⟩ := base_sum (norm_nonneg S) budget rounding
  rw [eq] at energy
  exact no_gain hd (norm_nonneg S) (add_nonneg (norm_nonneg u) (norm_nonneg v))
    d m (by linarith) (by linarith) offset
    (by linarith only [energy,middle_bound S O u v])

/-- Cancellation of the vertical offset when the tip rows are together.
B is the base sum of squared heights and h the middle height. -/
theorem vertical_loss {a Z q h B T : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ Z)
    (small : |q| ≤ 0.0001) (mid : |h| ≤ 0.5)
    (base : B ≤ 3*q^2 + 0.501*Z)
    (sum : |T+3*q| ≤ Z) (third : |h+3*q| ≤ Z+a)
    (gain : 2+6*q^2+2*T^2/3 < 2-2*a+a^2+h^2+B) :
    2*a-a^2 < 0.501*(a+2*Z)+0.0004*Z := by
  have e : |h-3*q| ≤ 0.501 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp mid,abs_le.mp small]
  have p := (le_abs_self ((h+3*q)*(h-3*q))).trans
    (by rw [abs_mul]; exact mul_le_mul third e (abs_nonneg _) (by positivity) :
      |(h+3*q)*(h-3*q)| ≤ (Z+a)*0.501)
  have r := (le_abs_self (q*(T+3*q))).trans
    (by rw [abs_mul]; exact mul_le_mul small sum (abs_nonneg _) (by norm_num) :
      |q*(T+3*q)| ≤ 0.0001*Z)
  linarith only [gain,base,p,r,sq_nonneg (T+3*q)]

end TriangularDuopyramid.Tips
