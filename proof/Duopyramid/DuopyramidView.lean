module
public import Duopyramid.DuopyramidCertificate

@[expose] public section
namespace TriangularDuopyramid.Wiring
open Packed Nuclear Sparse
open scoped Matrix
noncomputable section

open scoped RealInnerProductSpace
local notation "E3" => EuclideanSpace ℝ J
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "Rot" => Matrix (Fin 4) (Fin 4) ℝ
local notation "Basis3" => OrthonormalBasis J ℝ E3
variable {R : Rot}

theorem score_probe (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (B : Basis3) :
    Probe (fun k => scoresOf R (B k)) := by
  constructor
  · intro k
    simp only [Balanced,scoresOf,LinearMap.coe_mk,AddHom.coe_mk,← inner_add_right,
      ← map_add,centers.1,centers.2,map_zero,inner_zero_right,and_self]
  · intro k l
    have xy := shadow_frame R hr (B k + B l)
    have xx := shadow_frame R hr (B k)
    have yy := shadow_frame R hr (B l)
    simp only [inner_add_left,inner_add_right,add_sq,Finset.sum_add_distrib,mul_assoc,
      ← Finset.mul_sum,real_inner_comm (B k) (B l)] at xy
    have ortho := orthonormal_iff_ite.mp B.orthonormal k l
    simp only [scoresOf,LinearMap.coe_mk,AddHom.coe_mk]
    split_ifs at ortho ⊢ <;> linarith

theorem projected_sq (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (B : Basis3) (i : I) :
    ∑ k, scoresOf R (B k) i ^ 2 = ⟪vertex i,vertex i⟫ - ⟪axis R,vertex i⟫ ^ 2 := by
  let x := vertex i
  have parseval : ∑ k, scoresOf R (B k) i ^ 2 = ⟪view R x,view R x⟫ := by
    rw [← B.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro k _
    rw [real_inner_comm (B k),sq]
    rfl
  rw [parseval]
  have h : Rᵀ * R = 1 := mul_eq_one_comm.mp
    ((Matrix.mem_orthogonalGroup_iff _ _).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hr).1)
  have dot (a b : E4) : ⟪a,b⟫ = a.ofLp ⬝ᵥ b.ofLp := by
    simp [PiLp.inner_apply,dotProduct,mul_comm]
  have iso : ⟪R.toEuclideanLin x,R.toEuclideanLin x⟫ = ⟪x,x⟫ := by
    rw [dot,dot,Matrix.toLpLin_apply]
    change (R *ᵥ x.ofLp) ⬝ᵥ (R *ᵥ x.ofLp) = _
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  have last : R.toEuclideanLin x 3 = ⟪axis R,x⟫ := by
    simp [axis,Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,PiLp.inner_apply,mul_comm]
  change _ = ⟪x,x⟫ - ⟪axis R,x⟫ ^ 2
  rw [← iso,← last]
  simp only [view,LinearMap.comp_apply,PiLp.inner_apply,
    Fin.sum_univ_four,Real.inner_apply,sq,add_sub_cancel_right]
  exact Fin.sum_univ_three _

theorem load_eq (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (B : Basis3) :
    load (fun k => scoresOf R (B k)) = 12 - 6 * tiltA (axis R) := by
  have eq : load (fun k => scoresOf R (B k)) =
      (∑ k, scoresOf R (B k) 0 ^ 2) + (∑ k, scoresOf R (B k) 1 ^ 2) +
      (∑ k, scoresOf R (B k) 2 ^ 2) := by simp [Fin.sum_univ_three,load,left]; ring
  rw [eq,projected_sq hr,projected_sq hr,projected_sq hr]
  simp only [PiLp.inner_apply]
  simp [vertex,Fin.sum_univ_four,tiltA]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

theorem load_swap {Y : Columns} (p : Probe Y) : load (re exchange Y) + load Y = 18 := by
  have q (k) : left (re exchange Y k) + left (Y k) = 6 := by
    have eq := p.2 k k
    simp [Fin.sum_univ_six,← sq] at eq
    change Y k 3 ^ 2 + Y k 4 ^ 2 + Y k 5 ^ 2 + left (Y k) = 6
    unfold left
    linarith
  unfold load
  linarith [q 0,q 1,q 2]


theorem adapted (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (x : E4)
    (perp : ⟪axis R,x⟫ = 0) (pos : 0 < ⟪x,x⟫) :
    ∃ B : Basis3, ∀ i, ⟪x,vertex i⟫ = 0 → scoresOf R (B 1) i = 0 := by
  let v := (Real.sqrt ⟪x,x⟫)⁻¹ • view R x
  have unit : ⟪v,v⟫ = 1 := by
    unfold v
    rw [real_inner_smul_left,real_inner_smul_right,screen_inner hr perp]
    have p := Real.sqrt_pos.mpr pos
    field_simp
    nlinarith [Real.sq_sqrt pos.le]
  have ortho : Orthonormal ℝ (({1} : Set J).domRestrict (fun _ => v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [ite_eq_left (Subsingleton.elim i j)]
    exact unit
  obtain ⟨B,e⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simp [J]) ortho
  refine ⟨B,fun i hz => ?_⟩
  rw [e 1 (by simp)]
  change ⟪v,view R (vertex i)⟫ = 0
  unfold v
  rw [real_inner_smul_left,screen_inner hr perp,hz,mul_zero]

theorem view_certificate (hr : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (ht : ¬ EqualTilt R) :
    ∃ B : Basis3, Certificate (fun k => scoresOf R (B k)) prices := by
  let u := axis R
  have sum : tiltA u + tiltB u = 1 := tilt_sum hr
  change tiltA u ≠ tiltB u at ht
  rcases lt_or_gt_of_ne ht with h|h
  · let x : E4 := WithLp.toLp 2 ![0,0,-u 3,u 2]
    have perp : ⟪u,x⟫ = 0 := by simp [x,PiLp.inner_apply,Fin.sum_univ_four]; ring
    have size : ⟪x,x⟫ = tiltB u := by
      simp only [PiLp.inner_apply]
      simp [x,Fin.sum_univ_four,tiltB]; ring
    obtain ⟨B,z⟩ := adapted hr x perp (by rw [size]; linarith)
    have p := score_probe hr B
    refine ⟨B,certificate_re exchange ⟨probe_re (.inr exchange_flip) p,?_,?_⟩⟩
    · change scoresOf R (B 1) 0 = 0 ∧ scoresOf R (B 1) 1 = 0 ∧ scoresOf R (B 1) 2 = 0
      exact ⟨z _ (by simp [x,vertex,PiLp.inner_apply,Fin.sum_univ_four]),
        z _ (by simp [x,vertex,PiLp.inner_apply,Fin.sum_univ_four]),
        z _ (by simp [x,vertex,PiLp.inner_apply,Fin.sum_univ_four])⟩
    · have e := load_swap p
      rw [load_eq hr] at e
      linarith
  · let x : E4 := WithLp.toLp 2 ![-u 1,u 0,0,0]
    have perp : ⟪u,x⟫ = 0 := by simp [x,PiLp.inner_apply,Fin.sum_univ_four]; ring
    have size : ⟪x,x⟫ = tiltA u := by
      simp only [PiLp.inner_apply]
      simp [x,Fin.sum_univ_four,tiltA]; ring
    obtain ⟨B,z⟩ := adapted hr x perp (by rw [size]; linarith)
    refine ⟨B,certificate ⟨score_probe hr B,?_,?_⟩⟩
    · exact ⟨z _ (by simp [x,vertex,PiLp.inner_apply,Fin.sum_univ_four]),
        z _ (by simp [x,vertex,PiLp.inner_apply,Fin.sum_univ_four]),
        z _ (by simp [x,vertex,PiLp.inner_apply,Fin.sum_univ_four])⟩
    · rw [load_eq hr]
      linarith

end
end TriangularDuopyramid.Wiring
