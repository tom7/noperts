module

public import Duopyramid.DuopyramidSpread

/-!
# Weighted spread of triples

Give the third screen direction weight twice the tilt difference.
Both original triangles then have exactly the same weighted spread.
We need only bound the spread of triples of outer vertices.
-/

@[expose] public section

namespace TriangularDuopyramid

open scoped RealInnerProductSpace Matrix Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Rot" => Matrix (Fin 4) (Fin 4) ℝ

noncomputable def weighted (x y z : E3) (d : ℝ) (a b c : E3) :=
  spread x y a b c + d * spread z z a b c

namespace Weighted

variable {R : Rot} {x y z : E3} {d : ℝ}

private theorem cycle (a b c : E3) :
    weighted x y z d a b c = weighted x y z d b c a := by
  unfold weighted spread
  rw [show b+c+a = a+b+c by abel]
  ring

private theorem swap (a b c : E3) :
    weighted x y z d a b c = weighted x y z d b a c := by
  unfold weighted spread
  rw [add_comm b a]
  ring

private theorem convex_step (x y a b c e : E3) (r s : ℝ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s = 1) :
    spread x y (r • a + s • b) c e ≤ r * spread x y a c e + s * spread x y b c e := by
  have comb : r • a + s • b + c + e = r • (a+c+e) + s • (b+c+e) := by
    rw [show s = 1-r by linarith]; module
  unfold spread
  rw [comb, interpolate _ _ _ _ _ _ hrs, interpolate _ _ _ _ _ _ hrs,
    show a+c+e-(b+c+e) = a-b by abel]
  have nn : 0 ≤ radius x y (a-b) := by unfold radius; positivity
  linarith only [mul_nonneg (mul_nonneg hr hs) nn,
    congrArg (fun t => t * (radius x y c + radius x y e)) hrs]

private theorem extend (hd : 0 ≤ d) {b c : E3} {m : ℝ}
    (h : ∀ i, weighted x y z d (v R i) b c ≤ m)
    (a : E3) (ha : a ∈ shadow R) : weighted x y z d a b c ≤ m := by
  obtain ⟨q,hq,rfl⟩ := ha
  change q ∈ {u : E4 | weighted x y z d (view R u) b c ≤ m}
  refine convexHull_min ?_ ?_ hq
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact h i
  · intro u hu w hw r s hr hs hrs
    simp only [Set.mem_ofPred_eq, map_add, map_smul, weighted] at hu hw ⊢
    have e := add_le_add (mul_le_mul_of_nonneg_left hu hr) (mul_le_mul_of_nonneg_left hw hs)
    rw [← add_mul, hrs, one_mul] at e
    linarith only [e, convex_step x y (view R u) (view R w) b c r s hr hs hrs,
      mul_le_mul_of_nonneg_left (convex_step z z (view R u) (view R w) b c r s hr hs hrs) hd]

private theorem total {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) :
    spread x y (t+p 0) (t+p 1) (t+p 2) + spread x y (t+p 3) (t+p 4) (t+p 5) =
      18*s^2*(⟪x,x⟫ + ⟪y,y⟫) := by
  have ex := hc.2.2.2 x
  have ey := hc.2.2.2 y
  rw [Fin.sum_univ_six] at ex
  rw [Fin.sum_univ_six] at ey
  have tr (a b c : E3) (hs : a+b+c = 0) :
      spread x y (t+a) (t+b) (t+c) = 3*(radius x y a + radius x y b + radius x y c) := by
    have e : c = -(a+b) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hs)
    rw [e]
    simp only [spread, radius, inner_add_right, inner_neg_right]
    ring
  rw [tr _ _ _ hc.2.1, tr _ _ _ hc.2.2.1]
  unfold radius
  linarith

/-- The three directions can absorb arbitrary nonnegative scales. -/
theorem bound_general (hd : 0 ≤ d) {m : ℝ} (pos : 0 < m)
    (trace_eq : ⟪x,x⟫ + ⟪y,y⟫ + d*(⟪z,z⟫ + ⟪z,z⟫) = m)
    (h : ∀ i j k, weighted x y z d (v R i) (v R j) (v R k) ≤ 9*m)
    {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) : s ≤ 1 := by
  have b (i j k) : weighted x y z d (t+p i) (t+p j) (t+p k) ≤ 9*m := by
    refine extend hd (fun a => ?_) _ (hc.1 i)
    rw [cycle]
    refine extend hd (fun b => ?_) _ (hc.1 j)
    rw [cycle]
    refine extend hd (fun c => ?_) _ (hc.1 k)
    rw [cycle]
    exact h a b c
  have e := add_le_add (b 0 1 2) (b 3 4 5)
  unfold weighted at e
  by_contra! hs
  have gain : 0 < m*(s^2-1) := mul_pos pos (by nlinarith)
  linarith only [gain,e,total (x := x) (y := y) hc,
    congrArg (fun a => d*a) (total (x := z) (y := z) hc),
    congrArg (fun a => s^2*a) trace_eq]

/-- A vertex-only certificate for an arbitrary nonnegative weight. -/
theorem bound (hd : 0 ≤ d) (hx : ⟪x,x⟫ = 1) (hy : ⟪y,y⟫ = 1) (hz : ⟪z,z⟫ = 1)
    (h : ∀ i j k, weighted x y z d (v R i) (v R j) (v R k) ≤ 18*(1+d))
    {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) : s ≤ 1 := by
  apply bound_general (x := x) (y := y) (z := z) hd
    (m := 2*(1+d)) (by linarith) (by rw [hx,hy,hz]; ring) _ hc
  intro i j k
  linarith only [h i j k]

private theorem distinct_energy (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hz : ⟪z,z⟫ = 1) {i j k : Fin 6} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ⟪z,v R i⟫^2 + ⟪z,v R j⟫^2 + ⟪z,v R k⟫^2 ≤ 6 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({i,j,k} : Finset (Fin 6)))
    (f := fun a => ⟪z,v R a⟫^2) (fun a _ _ => sq_nonneg _)
  rw [Finset.sum_insert (by simp [ij,ik]), Finset.sum_insert (by simp [jk]),
    Finset.sum_singleton, shadow_frame R hr z, hz] at h
  linarith

private theorem complement {i j : Fin 6} (ij : i ≠ j)
    (same : i.val < 3 ↔ j.val < 3) :
    ∃ k : Fin 6, i ≠ k ∧ j ≠ k ∧ (i.val < 3 ↔ k.val < 3) ∧ v R i + v R j = -v R k := by
  have e₁ : v R 0 + v R 1 + v R 2 = 0 := by
    unfold v; rw [← map_add, ← map_add, centers.1, map_zero]
  have e₂ : v R 3 + v R 4 + v R 5 = 0 := by
    unfold v; rw [← map_add, ← map_add, centers.2, map_zero]
  have go (a b c : Fin 6) (e : v R a + v R b + v R c = 0) :
      v R a + v R b = -v R c ∧ v R a + v R c = -v R b ∧ v R b + v R c = -v R a :=
    ⟨eq_neg_of_add_eq_zero_left e, eq_neg_of_add_eq_zero_left (by rw [add_right_comm]; exact e),
      eq_neg_of_add_eq_zero_left (by rw [add_comm, ← add_assoc]; exact e)⟩
  obtain ⟨a,b,c⟩ := go 0 1 2 e₁
  obtain ⟨d,e,f⟩ := go 3 4 5 e₂
  fin_cases i <;> fin_cases j <;> norm_num at ij <;> norm_num at same
  · exact ⟨2, by decide, by decide, by decide, a⟩
  · exact ⟨1, by decide, by decide, by decide, b⟩
  · exact ⟨2, by decide, by decide, by decide, (add_comm _ _).trans a⟩
  · exact ⟨0, by decide, by decide, by decide, c⟩
  · exact ⟨1, by decide, by decide, by decide, (add_comm _ _).trans b⟩
  · exact ⟨0, by decide, by decide, by decide, (add_comm _ _).trans c⟩
  · exact ⟨5, by decide, by decide, by decide, d⟩
  · exact ⟨4, by decide, by decide, by decide, e⟩
  · exact ⟨5, by decide, by decide, by decide, (add_comm _ _).trans d⟩
  · exact ⟨3, by decide, by decide, by decide, f⟩
  · exact ⟨4, by decide, by decide, by decide, (add_comm _ _).trans e⟩
  · exact ⟨3, by decide, by decide, by decide, (add_comm _ _).trans f⟩

structure Test (R : Rot) (x y z : E3) (l h : ℝ) (S : Fin 6 → Prop) : Prop where
  rot : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ
  units : ⟪x,x⟫ = 1 ∧ ⟪y,y⟫ = 1 ∧ ⟪z,z⟫ = 1
  total : l+h = 1
  order : l ≤ h
  belt : h-l ≤ 1/3
  block : ∀ i j, (S i ↔ S j) ↔ (i.val < 3 ↔ j.val < 3)
  inner : ∀ i, S i → radius x y (v R i) = 4*l ∧ |⟪z,v R i⟫| ≤ 2
  outer : ∀ i, ¬S i → radius x y (v R i) = 4*h ∧ ⟪z,v R i⟫ = 0
  gap : ∀ i j, S i → ¬S j → 12*(h-l) ≤ radius x y (v R i - v R j)

/-- Keep each squared score in both the repeat and mixed constraints. -/
structure ScoreTest (R : Rot) (x y z : E3) (l h : ℝ) (S : Fin 6 → Prop) : Prop where
  rot : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ
  units : ⟪x,x⟫ = 1 ∧ ⟪y,y⟫ = 1 ∧ ⟪z,z⟫ = 1
  total : l+h = 1
  order : l ≤ h
  edge : ∀ i, S i → (h-l)*(18-12*⟪z,v R i⟫^2) ≤ 6
  block : ∀ i j, (S i ↔ S j) ↔ (i.val < 3 ↔ j.val < 3)
  inner : ∀ i, S i → radius x y (v R i) = 4*l ∧ |⟪z,v R i⟫| ≤ 2
  outer : ∀ i, ¬S i → radius x y (v R i) = 4*h ∧ ⟪z,v R i⟫ = 0
  gap : ∀ i j, S i → ¬S j →
    (h-l)*(12-8*⟪z,v R i⟫^2) ≤ radius x y (v R i - v R j) ∧
    (h-l)*(4*⟪z,v R i⟫^2-12) ≤ radius x y (v R i - v R j)

namespace ScoreTest
variable {l h : ℝ} {S : Fin 6 → Prop} (T : ScoreTest R x y z l h S)
include T

private theorem repeated (i j : Fin 6) :
    weighted x y z (h-l) (v R i) (v R i) (v R j) ≤ 36*h := by
  have id (a b : E3) :
      spread x y a a b = 4*(radius x y a + radius x y b) - 2*radius x y (a+b) := by
    simp only [spread, radius, inner_add_right]; ring
  have zz : spread z z (v R i) (v R i) (v R j) = 4*(⟪z,v R i⟫-⟪z,v R j⟫)^2 := by
    simp only [spread, radius, inner_add_right]; ring
  have nn : 0 ≤ radius x y (v R i + v R j) := by unfold radius; positivity
  have hd := sub_nonneg.mpr T.order
  unfold weighted
  rw [id]
  by_cases hi : S i <;> by_cases hj : S j
  · have a := (T.inner i hi).1
    have b := (T.inner j hj).1
    by_cases ij : i = j
    · subst j
      rw [zz]
      have hn : 0 ≤ radius x y (v R i) := by unfold radius; positivity
      linarith [T.order]
    obtain ⟨k,ik,jk,hk,eq⟩ := complement (R := R) ij ((T.block i j).mp (iff_of_true hi hj))
    have sk := ((T.block i k).mpr hk).mp hi
    have ub : spread z z (v R i) (v R i) (v R j) ≤ 48-12*⟪z,v R k⟫^2 := by
      have es : ⟪z,v R i⟫ + ⟪z,v R j⟫ = -⟪z,v R k⟫ := by
        rw [← inner_add_right,eq,inner_neg_right]
      rw [zz]
      linarith only [distinct_energy T.rot T.units.2.2 ij ik jk,
        congrArg (fun a : ℝ => a^2) es]
    rw [eq, show radius x y (-v R k) = radius x y (v R k) by simp [radius]]
    linarith only [a,b,T.total,T.edge k sk,(T.inner k sk).1,mul_le_mul_of_nonneg_left ub hd]
  · obtain ⟨a,b⟩ := T.inner i hi
    obtain ⟨c,e⟩ := T.outer j hj
    rw [zz, e, sub_zero]
    have ub : ⟪z,v R i⟫^2 ≤ 4 := by nlinarith [abs_le.mp b]
    linarith [T.total,T.order,mul_le_mul_of_nonneg_left ub hd]
  · obtain ⟨a,b⟩ := T.outer i hi
    obtain ⟨c,e⟩ := T.inner j hj
    rw [zz, b, zero_sub, neg_sq]
    have ub : ⟪z,v R j⟫^2 ≤ 4 := by nlinarith [abs_le.mp e]
    linarith [T.total,T.order,mul_le_mul_of_nonneg_left ub hd]
  · rw [zz, (T.outer i hi).2, (T.outer j hj).2]
    linarith [(T.outer i hi).1, (T.outer j hj).1, T.order, T.total]

private theorem mixed {i j k : Fin 6} (hi : S i) (hj : ¬S j)
    (_ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    weighted x y z (h-l) (v R i) (v R j) (v R k) ≤ 36*h := by
  have hd := sub_nonneg.mpr T.order
  obtain ⟨a,b⟩ := T.inner i hi
  obtain ⟨c,e⟩ := T.outer j hj
  unfold weighted
  by_cases hk : S k
  · obtain ⟨m,im,km,hm,eq⟩ := complement (R := R) ik ((T.block i k).mp (iff_of_true hi hk))
    have lb := T.gap m j (((T.block i m).mpr hm).mp hi) hj
    have ub : spread z z (v R i) (v R j) (v R k) ≤ 36-8*⟪z,v R m⟫^2 := by
      have es : ⟪z,v R i + v R j + v R k⟫ = -⟪z,v R m⟫ := by
        rw [add_right_comm,eq,inner_add_right,inner_neg_right,e,add_zero]
      rw [spread]
      simp only [radius,es,e]
      linarith only [distinct_energy T.rot T.units.2.2 ik im km]
    rw [spread]
    rw [show v R i + v R j + v R k = -(v R m - v R j) by rw [add_right_comm, eq]; abel]
    rw [show radius x y (-(v R m - v R j)) = radius x y (v R m - v R j) by simp only [radius, inner_neg_right, neg_sq]]
    linarith [lb.1, (T.inner k hk).1, mul_le_mul_of_nonneg_left ub hd]
  · obtain ⟨m,_,_,hm,eq⟩ := complement (R := R) jk ((T.block j k).mp (iff_of_false hj hk))
    have lb := T.gap i m hi (fun h => hj (((T.block j m).mpr hm).mpr h))
    have ub : spread z z (v R i) (v R j) (v R k) = 4*⟪z,v R i⟫^2 := by
      simp only [spread,radius,inner_add_right,e,(T.outer k hk).2]
      ring
    rw [spread]
    rw [add_assoc (v R i), eq, ← sub_eq_add_neg]
    rw [ub]
    linarith [lb.2, (T.outer k hk).1]

theorem valid {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) :
    s ≤ 1 := by
  have hd := sub_nonneg.mpr T.order
  refine bound hd T.units.1 T.units.2.1 T.units.2.2 ?_ hc
  intro i j k
  rw [show 18*(1+(h-l)) = 36*h by linarith [T.total]]
  by_cases ij : i = j
  · subst j; exact T.repeated i k
  by_cases ik : i = k
  · subst k; rw [cycle,cycle]; exact T.repeated i j
  by_cases jk : j = k
  · subst k; rw [cycle]; exact T.repeated j i
  have nn : 0 ≤ radius x y (v R i + v R j + v R k) := by unfold radius; positivity
  by_cases hi : S i <;> by_cases hj : S j <;> by_cases hk : S k
  · have ub : spread z z (v R i) (v R j) (v R k) ≤ 36 := by
      unfold spread radius
      linarith [distinct_energy T.rot T.units.2.2 ij ik jk,
        sq_nonneg ⟪z,v R i + v R j + v R k⟫]
    rw [weighted, spread]
    linarith [mul_le_mul_of_nonneg_left ub hd, (T.inner i hi).1, (T.inner j hj).1,
      (T.inner k hk).1]
  · rw [cycle]; exact T.mixed hj hk jk (Ne.symm ij) (Ne.symm ik)
  · exact T.mixed hi hj ij ik jk
  · exact T.mixed hi hj ij ik jk
  · rw [swap]; exact T.mixed hj hi (Ne.symm ij) jk ik
  · rw [swap]; exact T.mixed hj hi (Ne.symm ij) jk ik
  · rw [cycle,cycle]; exact T.mixed hk hi (Ne.symm ik) (Ne.symm jk) ij
  · have zero : spread z z (v R i) (v R j) (v R k) = 0 := by
      simp [spread,radius,inner_add_right,(T.outer i hi).2,(T.outer j hj).2,(T.outer k hk).2]
    rw [weighted,zero,spread]
    linarith [(T.outer i hi).1,(T.outer j hj).1,(T.outer k hk).1]

end ScoreTest

theorem Test.valid {l h : ℝ} {S : Fin 6 → Prop} (T : Test R x y z l h S)
    {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) : s ≤ 1 := by
  have hd := sub_nonneg.mpr T.order
  suffices ScoreTest R x y z l h S from this.valid hc
  refine ⟨T.rot,T.units,T.total,T.order,?_,T.block,T.inner,T.outer,?_⟩
  · intro i _
    linarith only [T.belt,mul_nonneg hd (sq_nonneg ⟪z,v R i⟫)]
  · intro i j hi hj
    have ub : ⟪z,v R i⟫^2 ≤ 4 := by nlinarith [abs_le.mp (T.inner i hi).2]
    constructor <;> linarith only [T.gap i j hi hj,mul_nonneg hd (sq_nonneg ⟪z,v R i⟫),
      mul_le_mul_of_nonneg_left ub hd,hd]
end Weighted

/-- Only the nine cross pairs need testing. -/
noncomputable def chord (u : E4) (i j : Fin 6) : ℝ :=
  ⟪first u, vertex i - vertex j⟫^2 + ⟪second u, vertex i - vertex j⟫^2

def Belt (u : E4) : Prop :=
  |tiltA u - tiltB u| ≤ 1/3 ∧
  ∀ i j : Fin 6, i.val < 3 → 3 ≤ j.val → 12*|tiltA u - tiltB u| ≤ chord u i j

/-- The screen axes may also be obtained by reflecting one triangle. -/
theorem bound_of_screen {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    {x y : E3} (hx : ⟪x,x⟫ = 1) (hy : ⟪y,y⟫ = 1)
    (belt : |tiltA (axis R) - tiltB (axis R)| ≤ 1/3)
    (gap : ∀ i j : Fin 6, i.val < 3 → 3 ≤ j.val →
      12 * |tiltA (axis R) - tiltB (axis R)| ≤ radius x y (v R i - v R j))
    (rad : ∀ i : Fin 6, radius x y (v R i) =
      if i.val < 3 then 4*tiltB (axis R) else 4*tiltA (axis R))
    {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) : s ≤ 1 := by
  let u := axis R
  have total : tiltA u + tiltB u = 1 := tilt_sum hr
  rcases le_total (tiltB u) (tiltA u) with h|h
  · let w : E4 := WithLp.toLp 2 ![-u 1, u 0, 0, 0]
    have ho : ⟪u, w⟫ = 0 := by
      simp [w, PiLp.inner_apply, Fin.sum_univ_four]; ring
    have hp : 0 < ⟪w, w⟫ := by
      rw [PiLp.inner_apply]
      simp [w, Fin.sum_univ_four]
      unfold tiltA at total h
      nlinarith
    obtain ⟨z, hz, le, zero⟩ := test_direction hr ho hp
    suffices Weighted.Test R x y z (tiltB u) (tiltA u) (fun i => i.val < 3) from this.valid hc
    refine ⟨hr, ⟨hx,hy,hz⟩, by linarith, h, (le_abs_self _).trans belt,
      fun _ _ => Iff.rfl, ?_, ?_, ?_⟩
    · intro i hi
      exact ⟨by simpa [hi] using rad i, le i⟩
    · intro i hi
      refine ⟨by simpa [hi] using rad i, zero i ?_⟩
      fin_cases i <;> norm_num at hi <;> norm_num [w, vertex, PiLp.inner_apply, Fin.sum_univ_four]
    · intro i j hi hj
      simpa only [u, abs_of_nonneg (sub_nonneg.mpr h)] using gap i j hi (le_of_not_gt hj)
  · let w : E4 := WithLp.toLp 2 ![0, 0, -u 3, u 2]
    have ho : ⟪u, w⟫ = 0 := by
      simp [w, PiLp.inner_apply, Fin.sum_univ_four]; ring
    have hp : 0 < ⟪w, w⟫ := by
      rw [PiLp.inner_apply]
      simp [w, Fin.sum_univ_four]
      unfold tiltB at total h
      nlinarith
    obtain ⟨z, hz, le, zero⟩ := test_direction hr ho hp
    suffices Weighted.Test R x y z (tiltA u) (tiltB u) (fun i => ¬ i.val < 3) from this.valid hc
    refine ⟨hr, ⟨hx,hy,hz⟩, total, h, (le_abs_self _).trans (by rwa [abs_sub_comm]),
      fun _ _ => not_iff_not, ?_, ?_, ?_⟩
    · intro i hi
      exact ⟨by simpa [hi] using rad i, le i⟩
    · intro i hi
      refine ⟨by simpa [not_not.mp hi] using rad i, zero i ?_⟩
      fin_cases i <;> norm_num at hi <;> norm_num [w, vertex, PiLp.inner_apply, Fin.sum_univ_four]
    · intro i j hi hj
      rw [← neg_sub (v R j) (v R i), show ∀ a, radius x y (-a) = radius x y a by
        intro a; simp [radius]]
      simpa only [u, abs_of_nonpos (sub_nonpos.mpr h), neg_sub] using
        gap j i (not_not.mp hj) (le_of_not_gt hi)

theorem bound_of_belt {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hg : Belt (axis R)) {s : ℝ} {t : E3} {p : Fin 6 → E3}
    (hc : Configuration R s t p) : s ≤ 1 := by
  let u := axis R
  let x := view R (first u)
  let y := view R (second u)
  obtain ⟨hx, hy, _⟩ := unit_pair hr
  obtain ⟨fx, fy, _⟩ := perpendicular u
  have gap (i j : Fin 6) (hi : i.val < 3) (hj : 3 ≤ j.val) :
      12 * |tiltA u - tiltB u| ≤ radius x y (v R i - v R j) := by
    unfold radius x y v
    rw [← map_sub, screen_inner hr fx, screen_inner hr fy]
    exact hg.2 i j hi hj
  have belt : |tiltA u - tiltB u| ≤ 1/3 := hg.1
  have rad (i : Fin 6) : radius x y (v R i) =
      if i.val < 3 then 4*tiltB u else 4*tiltA u := circles hr i
  exact bound_of_screen hr hx hy belt gap rad hc

/-- A unit direction certified here that fails the older 60δ test. -/
noncomputable def beltExample : E4 := WithLp.toLp 2 ![20/29, 0, 21/29, 0]

theorem belt_strict_gain :
    tiltA beltExample + tiltB beltExample = 1 ∧ Belt beltExample ∧
    ¬ Separated beltExample ∧ ∀ i j, ⟪beltExample, normal i j⟫ ≠ 0 := by
  refine ⟨by norm_num [tiltA, tiltB, beltExample],
    ⟨by norm_num [tiltA,tiltB,beltExample], ?_⟩, ?_, ?_⟩
  · intro i j hi hj
    fin_cases i <;> norm_num at hi <;> fin_cases j <;> norm_num at hj <;>
      norm_num [chord, tiltA, tiltB, beltExample, first, second, vertex, PiLp.inner_apply,
        Fin.sum_univ_four] <;> ring_nf <;>
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] <;> norm_num
  · intro h
    have e := h 0 3 0 (by decide) (by decide)
    norm_num [tiltA, tiltB, beltExample, first, second, vertex, PiLp.inner_apply,
      Fin.sum_univ_four] at e
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [normal, vertex, beltExample, PiLp.inner_apply, Fin.sum_univ_four]

end TriangularDuopyramid
