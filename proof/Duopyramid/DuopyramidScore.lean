module

public import Duopyramid.DuopyramidHopf

/-! A score-dependent enlargement of the Hopf region. -/

@[expose] public section

namespace TriangularDuopyramid

open scoped RealInnerProductSpace Matrix Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Rot" => Matrix (Fin 4) (Fin 4) ℝ

/-- w is the unit direction in the A plane perpendicular to the axis.
m is a lower bound on its three squared scores, capped at one. -/
theorem bound_of_scores {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (ord : tiltB (axis R) ≤ tiltA (axis R))
    {w : E4} (orth : ⟪axis R,w⟫ = 0) (unit : ⟪w,w⟫ = 1)
    (zero : ∀ i : Fin 6, 3 ≤ i.val → ⟪w,vertex i⟫ = 0)
    {m : ℝ} (cap : m ≤ 1)
    (scores : ∀ i : Fin 6, i.val < 3 → m ≤ ⟪w,vertex i⟫^2)
    (margins : ∀ k, (tiltA (axis R) - tiltB (axis R))*(3-2*m) ≤
      1 + ⟪pole k,hopf (axis R)⟫)
    {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) : s ≤ 1 := by
  let u := axis R
  let x := view R (first u)
  let y := view R (second u)
  let z := view R w
  let d := tiltA u - tiltB u
  have hd : 0 ≤ d := sub_nonneg.mpr ord
  have total : tiltA u + tiltB u = 1 := tilt_sum hr
  have sum : pole 0 + pole 1 + pole 2 = 0 := by
    ext i; fin_cases i <;> norm_num [pole]; ring
  have hi : ⟪pole 0, hopf u⟫ + ⟪pole 1, hopf u⟫ + ⟪pole 2, hopf u⟫ = 0 := by
    rw [← inner_add_left, ← inner_add_left, sum, inner_zero_left]
  have bound : d*(3-2*m) ≤ 1 := by
    dsimp only [d,u] at hi ⊢
    linarith only [hi,margins 0,margins 1,margins 2]
  have eq (i : Fin 6) : ⟪z,v R i⟫ = ⟪w,vertex i⟫ := screen_inner hr orth _
  have le (i : Fin 6) : |⟪z,v R i⟫| ≤ 2 := by
    rw [eq]
    have hn : ⟪vertex i, vertex i⟫ = 4 := by
      rw [PiLp.inner_apply]
      fin_cases i <;> norm_num [vertex, Fin.sum_univ_four, ← sq, Real.sq_sqrt]
    apply (abs_real_inner_le_norm _ _).trans
    rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner,unit,hn]
    norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4)]
  obtain ⟨hx,hy,_⟩ := unit_pair hr
  have rad (i : Fin 6) : radius x y (v R i) =
      if i.val < 3 then 4*tiltB u else 4*tiltA u := circles hr i
  suffices Weighted.ScoreTest R x y z (tiltB u) (tiltA u) (fun i => i.val < 3) from this.valid hc
  refine ⟨hr,⟨hx,hy,(screen_inner hr orth w).trans unit⟩,by linarith,ord,?_,
    fun _ _ => Iff.rfl,?_,?_,?_⟩
  · intro i h
    rw [eq]
    change d * _ ≤ _
    linarith only [bound,mul_le_mul_of_nonneg_left (scores i h) hd]
  · intro i h
    exact ⟨by simpa [h] using rad i,le i⟩
  · intro i h
    exact ⟨by simpa [h] using rad i,(eq i).trans (zero i (le_of_not_gt h))⟩
  · intro i j h hj
    obtain ⟨fx,fy,_⟩ := perpendicular u
    have dist : radius x y (v R i - v R j) = chord u i j := by
      unfold radius x y v
      rw [← map_sub,screen_inner hr fx,screen_inner hr fy]
      rfl
    rw [dist,chord_eq u i j h (le_of_not_gt hj),total]
    have lb : d*(3-2*m) ≤ 1 + ⟪pole (phaseIndex i j),hopf u⟫ := margins _
    have ub : ⟪z,v R i⟫^2 ≤ 4 := by nlinarith [abs_le.mp (le i)]
    change d*_ ≤ _ ∧ d*_ ≤ _
    constructor
    · rw [eq]
      linarith only [lb,mul_le_mul_of_nonneg_left (scores i h) hd]
    · linarith only [lb,mul_le_mul_of_nonneg_left cap hd,mul_le_mul_of_nonneg_left ub hd]

/-- Includes the arc (0,b,0,d) with d ≤ b ≤ 2d, and transverse
directions on either side of that arc. -/
theorem bound_of_edge_sector {R : Rot} (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    {b c d : ℝ} (axis_eq : axis R = WithLp.toLp 2 ![0,b,c,d])
    (hb : 0 ≤ b) (hd : 0 ≤ d) (ord : c^2+d^2 ≤ b^2)
    (sector : b*(d+Real.sqrt 3*|c|) ≤ 2*(c^2+d^2))
    {s : ℝ} {t : E3} {p : Fin 6 → E3} (hc : Configuration R s t p) : s ≤ 1 := by
  let w : E4 := WithLp.toLp 2 ![1,0,0,0]
  refine bound_of_scores hr ?_ (w := w) ?_ ?_ ?_ (m := 1) le_rfl ?_ ?_ hc
  · simpa [axis_eq,tiltA,tiltB] using ord
  · simp [w,axis_eq,PiLp.inner_apply,Fin.sum_univ_four]
  · rw [PiLp.inner_apply]; simp [w,Fin.sum_univ_four]
  · intro i hi
    fin_cases i <;> norm_num at hi <;> norm_num [w,vertex,PiLp.inner_apply,Fin.sum_univ_four]
  · intro i hi
    fin_cases i <;> norm_num at hi <;> norm_num [w,vertex,PiLp.inner_apply,Fin.sum_univ_four]
  · intro k
    have ht := tilt_sum hr
    simp [axis_eq,tiltA,tiltB] at ht
    have h1 := mul_le_mul_of_nonneg_left (le_abs_self c) (show 0 ≤ b*Real.sqrt 3 by positivity)
    have h2 := mul_le_mul_of_nonneg_left (neg_le_abs c) (show 0 ≤ b*Real.sqrt 3 by positivity)
    fin_cases k <;> norm_num [axis_eq,tiltA,tiltB,pole,hopf,PiLp.inner_apply,Fin.sum_univ_three] <;>
      linarith only [ht,h1,h2,sector,mul_nonneg hb hd,sq_nonneg c,sq_nonneg d]

noncomputable def scoreExample : E4 := WithLp.toLp 2 ![0,30/35,1/35,18/35]

theorem score_strict_gain :
    tiltA scoreExample + tiltB scoreExample = 1 ∧
    tiltA scoreExample - tiltB scoreExample = 23/49 ∧
    ¬ Belt scoreExample ∧ (∀ i j, ⟪scoreExample,normal i j⟫ ≠ 0) ∧
    ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, axis R = scoreExample →
      ∀ s t p, Configuration R s t p → s ≤ 1 := by
  have lo : 1 ≤ Real.sqrt 3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hi : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  refine ⟨by norm_num [tiltA,tiltB,scoreExample], by norm_num [tiltA,tiltB,scoreExample],
    fun h => ?_, ?_, ?_⟩
  · have e := h.1
    norm_num [tiltA,tiltB,scoreExample] at e
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [normal,vertex,scoreExample,PiLp.inner_apply,Fin.sum_univ_four] <;> linarith
  · intro R hr he s t p hc
    unfold scoreExample at he
    exact bound_of_edge_sector hr he (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; linarith) hc

end TriangularDuopyramid
