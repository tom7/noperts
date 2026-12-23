module
public import Duopyramid.DuopyramidParameters

@[expose] public section
namespace TriangularDuopyramid.Wiring
open Packed Nuclear Sparse
open scoped Matrix
noncomputable section

theorem no_bad {m} (bad : Bad m) : False := by
  obtain ⟨t,u,b,ok⟩ := canonical_bad bad
  obtain ⟨i,j,k,h⟩ := layout b
  obtain ⟨Y,w,frame,hw,pos,feas,uniq,fail⟩ := b.witness
  obtain ⟨tot,bal⟩ := (feasible_iff Y w).mp feas
  let x := take3 i j k w
  have recov : rebuild (masksOf t u) i j k x = w := h.reconstruct hw tot
  have proj := h.project x frame.probe
  rw [recov] at proj
  have inside := h.inside x (by
    intro l
    fin_cases l <;> simp [x,take3,pos]) (fun l => by rw [← h.slack_eq,recov]; exact pos _)
  have zero (l) : difference (screen Y (Enum.encode t u) (pointOf i j k x) l) = 0 := by
    rw [proj]; exact bal l
  apply fail
  rw [← proj]
  refine account_pay frame ok inside ?_ zero
  intro p d hp hd
  let z := weightsOf i j k p
  have ep : pointOf i j k z = p := roundtrip p hp
  have eq : rebuild (masksOf t u) i j k z = w := by
    apply uniq _ (h.supported z)
    rw [feasible_iff,← h.project z frame.probe,ep]
    refine ⟨sums _ _ _ _ _,fun l => ?_⟩
    rw [← discrepancy,hd]
    have null := (discrepancy Y _ _ l).trans (zero l)
    simp only [ev,inner4,Four.map] at null ⊢
    linear_combination d * null
  have ez : z = x := (h.recovered z).symm.trans (congrArg (take3 i j k) eq)
  rw [← ep,ez]

def prices : J → ℝ := ![1,2,1]

theorem uncenter {a : Scores} (ha : Balanced a) (b : Scores) :
    EdgeOn.dot a (EdgeOn.center b) = EdgeOn.dot a b := by
  have zero : ∑ i, a i = 0 := by rw [Fin.sum_univ_six]; linarith [ha.1,ha.2]
  simp [EdgeOn.dot,EdgeOn.center,shift,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,zero]

theorem certificate {Y : Columns} (h : Frame Y) : Certificate Y prices := by
  intro w pos feas _ inj U hu
  have good : Pay (imageRows Y w) := by
    by_contra fail
    obtain ⟨_,b⟩ := bad_of_failure h w pos feas inj fail
    exact no_bad b
  have p := good U hu
  unfold centered at p
  rw [uncenter (hu.1 0),uncenter (hu.1 1),uncenter (hu.1 2)] at p
  norm_num [pairing,Fin.sum_univ_three,prices]
  exact p

theorem certificate_re {Y : Columns} (e : I ≃ I) (h : Frame (re e Y)) :
    Certificate Y prices := by
  intro w pos feas _ _ U hu
  let idE := Equiv.refl I
  have eq := (feas_re (e:=idE) (.inl (fun _ => Iff.rfl)) e Y w).mpr feas
  have p := Nuclear.extend (certificate h) (reorder idE e w) (fun _ => pos _) eq U hu
  have same (k) : applyRows (re e Y k) (reorder idE e w) = applyRows (Y k) w :=
    congrFun (image_re idE e Y w) k
  simpa only [pairing,LinearMap.coe_mk,AddHom.coe_mk,same] using p

end
end TriangularDuopyramid.Wiring
