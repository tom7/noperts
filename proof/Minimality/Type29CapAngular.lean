module

public import Minimality.Type29CapCircuits
public import Mathlib.Analysis.Convex.Radon

@[expose] public section

open Finset Filter
open scoped RealInnerProductSpace

namespace Minimality.Split

/-- The part of a torque visible to the two free angular coordinates. -/
noncomputable def angularNormal (w q : ℝ³) : ℝ³ :=
  (⟪q,w⟫/⟪w,w⟫) • w-q

/-- The angular inequalities after fixing the spin and eliminating the
remaining angular coordinates. Axial torques give scalar tests. -/
noncomputable def AngularCircuitTest (w : ℝ³) (σ : ℝ) (Q : Finset ℝ³) : Prop :=
  (∀ q ∈ Q, angularNormal w q = 0 → 0 < σ*⟪q,w⟫) ∧
  ScreenTranslationCircuits w
    (fun q : {q : ↥Q // angularNormal w q.1 ≠ 0} => angularNormal w q.1.1)
    (fun q => σ*⟪q.1.1,w⟫/⟪w,w⟫)

private theorem angularNormal_perp {w : ℝ³} (hw : w ≠ 0) (q : ℝ³) :
    ⟪w,angularNormal w q⟫ = 0 := by
  rw [angularNormal,inner_sub_right,real_inner_smul_right,
    div_mul_cancel₀ _ (real_inner_self_pos.mpr hw).ne',real_inner_comm q w,sub_self]

/-- An exact motion-free characterization of a fixed-spin torque system. -/
theorem angularCircuitTest_iff {w : ℝ³} (hw : w ≠ 0) (σ : ℝ) (Q : Finset ℝ³) :
    AngularCircuitTest w σ Q ↔ ∃ ω : ℝ³, ⟪ω,w⟫ = σ ∧ ∀ q ∈ Q, 0 < ⟪q,ω⟫ := by
  classical
  let I := {q : ↥Q // angularNormal w q.1 ≠ 0}
  let : Fintype I := Fintype.ofFinite I
  let n (q : I) := angularNormal w q.1.1
  let A (q : I) := σ*⟪q.1.1,w⟫/⟪w,w⟫
  let z := (σ/⟪w,w⟫) • w
  have hw' : 0 < ⟪w,w⟫ := real_inner_self_pos.mpr hw
  have hz : ⟪w,z⟫ = σ := by
    dsimp only [z]
    rw [real_inner_smul_right,div_mul_cancel₀ _ hw'.ne']
  have htrans := screenTranslationCircuits_iff w hw n A
    (fun q => angularNormal_perp hw _) (fun q => q.2)
  have hrow (q a : ℝ³) (ha : ⟪w,a⟫ = 0) :
      ⟪q,a+z⟫ = σ*⟪q,w⟫/⟪w,w⟫-⟪angularNormal w q,a⟫ := by
    simp only [angularNormal,z,inner_add_right,inner_sub_left,real_inner_smul_right,
      real_inner_smul_left,ha,mul_zero,zero_sub,sub_neg_eq_add]
    ring
  constructor
  · rintro ⟨hzero,hQ⟩
    obtain ⟨a,ha,har⟩ := htrans.1 hQ
    refine ⟨a+z,?_,?_⟩
    · rw [real_inner_comm,inner_add_right,ha,hz,zero_add]
    · intro q hq
      rw [hrow q a ha]
      by_cases h0 : angularNormal w q = 0
      · rw [h0,inner_zero_left,sub_zero]
        exact div_pos (hzero q hq h0) hw'
      · exact sub_pos.mpr (har ⟨⟨q,hq⟩,h0⟩)
  · rintro ⟨ω,hω,hr⟩
    let a := ω-z
    have ha : ⟪w,a⟫ = 0 := by rw [inner_sub_right,real_inner_comm ω w,hω,hz,sub_self]
    have hωa : a+z = ω := sub_add_cancel _ _
    have hr' (q : ℝ³) (hq : q ∈ Q) :
        0 < σ*⟪q,w⟫/⟪w,w⟫-⟪angularNormal w q,a⟫ := by
      rw [← hrow q a ha,hωa]
      exact hr q hq
    refine ⟨?_,htrans.2 ⟨a,ha,fun q => sub_pos.mp (hr' q.1.1 q.1.2)⟩⟩
    intro q hq h0
    have h := hr' q hq
    rw [h0,inner_zero_left,sub_zero] at h
    exact (div_pos_iff.mp h).elim And.left (fun hn => (not_lt_of_gt hw' hn.2).elim)

/-- With one opposing pair on a support line of the transverse
angular normals, its scalar test suffices. All other nonzero normals
may be handled by increasing one common transverse angular component. -/
theorem angularCircuitTest_of_singlePair {w : ℝ³} (hw : w ≠ 0)
    (σ : ℝ) (Q : Finset ℝ³) {p q d : ℝ³} {l : ℝ}
    (hl : 0 < l)
    (hp0 : angularNormal w p ≠ 0)
    (hop : angularNormal w q = (-l) • angularNormal w p)
    (hdw : ⟪w,d⟫ = 0) (hdp : ⟪angularNormal w p,d⟫ = 0)
    (hside : ∀ r ∈ Q, r ≠ p → r ≠ q → angularNormal w r ≠ 0 →
      ⟪angularNormal w r,d⟫ < 0)
    (hzero : ∀ r ∈ Q, angularNormal w r = 0 → 0 < σ*⟪r,w⟫)
    (hpair : 0 < σ*(l*⟪p,w⟫+⟪q,w⟫)) :
    AngularCircuitTest w σ Q := by
  classical
  let I := {r : ↥Q // angularNormal w r.1 ≠ 0}
  let : Fintype I := Fintype.ofFinite I
  let n (r : ℝ³) := angularNormal w r
  let A (r : ℝ³) := σ*⟪r,w⟫/⟪w,w⟫
  have hw' : 0 < ⟪w,w⟫ := real_inner_self_pos.mpr hw
  have hbound : -A q/l < A p := by
    apply (div_lt_iff₀ hl).2
    have hh := div_pos hpair hw'
    change 0 < σ*(l*⟪p,w⟫+⟪q,w⟫)/⟪w,w⟫ at hh
    dsimp only [A]
    rw [mul_add,add_div] at hh
    linarith only [show σ*(l*⟪p,w⟫)/⟪w,w⟫ = σ*⟪p,w⟫/⟪w,w⟫*l by ring,hh]
  obtain ⟨m,hm,hmp⟩ := exists_between hbound
  let a := (m/⟪n p,n p⟫) • n p
  have ha : ⟪w,a⟫ = 0 := by rw [real_inner_smul_right,angularNormal_perp hw,mul_zero]
  have hap : ⟪n p,a⟫ = m := by
    rw [real_inner_smul_right,div_mul_cancel₀ _ (real_inner_self_pos.mpr hp0).ne']
  have hop' : n q = (-l) • n p := hop
  have hdp' : ⟪n p,d⟫ = 0 := hdp
  have linear (u : ℝ³) (s : ℝ) : ⟪u,a+s • d⟫ = ⟪u,a⟫+s*⟪u,d⟫ := by
    simp only [inner_add_right,real_inner_smul_right]
  have hq' : ⟪n q,a⟫ < A q := by
    rw [hop',real_inner_smul_left,hap]
    linarith only [(div_lt_iff₀ hl).mp hm]
  have hall : ∀ᶠ s : ℝ in atTop, ∀ r : I, ⟪n r.1.1,a+s • d⟫ < A r.1.1 := by
    apply Filter.eventually_all.2
    intro r
    let y := r.1.1
    by_cases h1 : y = p
    · exact Filter.Eventually.of_forall fun s => by
        change ⟪n y,a+s • d⟫ < A y
        rw [h1,linear,hap,hdp',mul_zero,add_zero]
        exact hmp
    by_cases h2 : y = q
    · exact Filter.Eventually.of_forall fun s => by
        have hdq : ⟪n q,d⟫ = 0 := by rw [hop',real_inner_smul_left,hdp',mul_zero]
        change ⟪n y,a+s • d⟫ < A y
        rw [h2,linear,hdq,mul_zero,add_zero]
        exact hq'
    have hd : ⟪n y,d⟫ < 0 := hside y r.1.2 h1 h2 r.2
    filter_upwards [eventually_gt_atTop ((⟪n y,a⟫-A y)/(-⟪n y,d⟫))] with s hs
    change ⟪n y,a+s • d⟫ < A y
    rw [linear]
    linarith only [(div_lt_iff₀ (neg_pos.mpr hd)).mp hs]
  obtain ⟨s,hs⟩ := hall.exists
  refine ⟨hzero,(screenTranslationCircuits_iff w hw
    (fun r : I => n r.1.1) (fun r => A r.1.1)
    (fun _ => angularNormal_perp hw _) (fun r => r.2)).2 ⟨a+s • d,?_,hs⟩⟩
  rw [linear,ha,hdw,mul_zero,add_zero]

/-- A determinant form of the one-pair test. The half-plane
direction is determined by the selected pair and its orientation. -/
theorem angularCircuitTest_of_singlePair_det {w : ℝ³} (hw : w ≠ 0)
    (σ : ℝ) (Q : Finset ℝ³) {p q : ℝ³} {l : ℝ} (hl : 0 < l)
    (ε : ℝ) (hp0 : angularNormal w p ≠ 0)
    (hop : angularNormal w q = (-l) • angularNormal w p)
    (hside : ∀ r ∈ Q, r ≠ p → r ≠ q → angularNormal w r ≠ 0 →
      0 < ε*det3 (angularNormal w p) (angularNormal w r) w)
    (hzero : ∀ r ∈ Q, angularNormal w r = 0 → 0 < σ*⟪r,w⟫)
    (hpair : 0 < σ*(l*⟪p,w⟫+⟪q,w⟫)) :
    AngularCircuitTest w σ Q := by
  let P := angularNormal w p
  let d := ε • cross P w
  have hdw : ⟪w,d⟫ = 0 := by
    rw [real_inner_smul_right,real_inner_comm (cross P w) w,inner_cross_right,mul_zero]
  have hdp : ⟪P,d⟫ = 0 := by
    rw [real_inner_smul_right,real_inner_comm (cross P w) P,inner_cross_left,mul_zero]
  refine angularCircuitTest_of_singlePair hw σ Q hl hp0 hop hdw hdp ?_ hzero hpair
  intro r hr hrp hrq hr0
  have he : ⟪angularNormal w r,d⟫ = -(ε*det3 P (angularNormal w r) w) := by
    simp only [d,inner3,PiLp.smul_apply,smul_eq_mul,cross_0,cross_1,cross_2,det3]
    ring
  rw [he]
  exact neg_neg_of_pos (hside r hr hrp hrq hr0)

end Minimality.Split

namespace Minimality.Split

noncomputable def oppositeNormalRatio {ι : Type*} (n : ι → ℝ³) (i j : ι) : ℝ :=
  -⟪n i,n j⟫/⟪n j,n j⟫

/-- The finite torque family from antiparallel pairs and positive triples. -/
noncomputable def screenTorqueRows {ι : Type*} [Fintype ι] (w : ℝ³)
    (n q : ι → ℝ³) : Finset ℝ³ := by
  classical
  let p := fun (ij : ι × ι) => oppositeNormalRatio n ij.1 ij.2
  let d := fun i j => det3 (n i) (n j) w
  exact ((univ.filter fun ij : ι × ι => 0 < p ij ∧ n ij.1+p ij • n ij.2 = 0).image
    (fun ij => q ij.1+p ij • q ij.2)) ∪
    ((univ.filter fun ijk : ι × ι × ι =>
      0 < d ijk.2.1 ijk.2.2 ∧ 0 < d ijk.2.2 ijk.1 ∧ 0 < d ijk.1 ijk.2.1).image
      (fun ijk => d ijk.2.1 ijk.2.2 • q ijk.1+d ijk.2.2 ijk.1 • q ijk.2.1+
        d ijk.1 ijk.2.1 • q ijk.2.2))

theorem screenTorqueRows_iff {ι : Type*} [Fintype ι] (w ω : ℝ³)
    (n q : ι → ℝ³) (hn : ∀ i, n i ≠ 0) :
    (∀ r ∈ screenTorqueRows w n q, 0 < ⟪r,ω⟫) ↔
      ScreenTranslationCircuits w n (fun i => ⟪q i,ω⟫) := by
  classical
  constructor
  · intro h
    constructor
    · intro i j l hl hsum
      have hl' : oppositeNormalRatio n i j = l := by
        have he := congrArg (fun v : ℝ³ => ⟪v,n j⟫) hsum
        simp only [inner_add_left,real_inner_smul_left,inner_zero_left] at he
        exact (div_eq_iff (real_inner_self_pos.mpr (hn j)).ne').2 (by linarith only [he])
      have hm : q i+l • q j ∈ screenTorqueRows w n q := by
        unfold screenTorqueRows
        exact mem_union_left _ (mem_image.2 ⟨(i,j),
          mem_filter.2 ⟨mem_univ _,by simpa only [hl'] using And.intro hl hsum⟩,by
            change q i+oppositeNormalRatio n i j • q j = q i+l • q j
            rw [hl']⟩)
      simpa only [inner_add_left,real_inner_smul_left] using h _ hm
    · intro i j k hi hj hk
      let d := fun i j => det3 (n i) (n j) w
      have hm : d j k • q i+d k i • q j+d i j • q k ∈ screenTorqueRows w n q := by
        unfold screenTorqueRows
        exact mem_union_right _ (mem_image.2 ⟨(i,j,k),
          mem_filter.2 ⟨mem_univ _,hi,hj,hk⟩,rfl⟩)
      simpa only [d,inner_add_left,real_inner_smul_left] using h _ hm
  · rintro ⟨hp,ht⟩ r hr
    unfold screenTorqueRows at hr
    rcases mem_union.1 hr with hr | hr
    · obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.1 hr
      obtain ⟨_,hl,he⟩ := mem_filter.1 hij
      simpa only [inner_add_left,real_inner_smul_left] using hp i j _ hl he
    · obtain ⟨⟨i,j,k⟩,hijk,rfl⟩ := mem_image.1 hr
      obtain ⟨_,hi,hj,hk⟩ := mem_filter.1 hijk
      simpa only [inner_add_left,real_inner_smul_left] using ht i j k hi hj hk

/-- All translation circuits of the rim's edge-endpoint motion rows. -/
noncomputable def rimTorqueRows {n k : ℕ} [NeZero k] (x : Fin n → ℝ³)
    (lab : ZMod k → Fin n) (w : ℝ³) : Finset ℝ³ :=
  let edge (i : ZMod k) := x (lab (i+1))-x (lab i)
  let N (ib : ZMod k × Bool) := cross (edge ib.1) w
  screenTorqueRows w N (fun ib => cross (N ib) (x (lab (if ib.2 then ib.1+1 else ib.1))))

theorem rimTorqueRows_iff {n k : ℕ} [NeZero k] (x : Fin n → ℝ³)
    (lab : ZMod k → Fin n) (w ω : ℝ³)
    (hn : ∀ i, cross (x (lab (i+1))-x (lab i)) w ≠ 0) :
    (∀ q ∈ rimTorqueRows x lab w, 0 < ⟪q,ω⟫) ↔ RimSpinCircuits x lab w ω := by
  have he (e y : ℝ³) : ⟪cross (cross e w) y,ω⟫ = det3 e (cross ω y) w := by
    simp only [inner3,det3,cross_0,cross_1,cross_2]
    ring
  let edge (i : ZMod k) := x (lab (i+1))-x (lab i)
  let N (ib : ZMod k × Bool) := cross (edge ib.1) w
  let Q (ib : ZMod k × Bool) := cross (N ib) (x (lab (if ib.2 then ib.1+1 else ib.1)))
  simpa only [rimTorqueRows,RimSpinCircuits,Q,N,edge,he] using
    screenTorqueRows_iff w ω N Q (fun ib => hn ib.1)

/-- If no angular velocity satisfies all strict torque rows, at most four
rows already preclude one. This treats both spin signs at once. -/
theorem torqueRows_small_obstruction (Q : Finset ℝ³)
    (h : ¬ ∃ ω : ℝ³, ∀ q ∈ Q, 0 < ⟪q, ω⟫) :
    ∃ T ⊆ Q, T.card ≤ 4 ∧ ¬ ∃ ω : ℝ³, ∀ q ∈ T, 0 < ⟪q, ω⟫ := by
  classical
  by_contra! hT
  let F (q : ℝ³) : Set ℝ³ := {ω | 0 < ⟪q, ω⟫}
  have hconv (q : ℝ³) : Convex ℝ (F q) := by
    intro a ha b hb r s hr hs hrs
    change 0 < ⟪q, a⟫ at ha
    change 0 < ⟪q, b⟫ at hb
    change 0 < ⟪q, r • a + s • b⟫
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rcases hr.eq_or_lt with h0 | hpos
    · have h1 : s = 1 := by linarith only [h0, hrs]
      simpa [← h0, h1] using hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hpos ha) (mul_nonneg hs hb.le)
  have hd : Module.finrank ℝ ℝ³ + 1 = 4 := by simp
  obtain ⟨ω, hω⟩ := Convex.helly_theorem' (𝕜 := ℝ) (F := F) (s := Q)
    (fun q _ => hconv q) (by
      intro T hTQ hc
      rw [hd] at hc
      obtain ⟨ω, hω⟩ := hT T hTQ hc
      exact ⟨ω, Set.mem_iInter₂.mpr hω⟩)
  exact h ⟨ω, Set.mem_iInter₂.mp hω⟩

/-- When two normals in a balanced translation circuit are evaluated
at one vertex, only the third normal and a relative position matter. -/
theorem sharedVertexTorque (n₁ n₂ n₃ a c : ℝ³) (r s t : ℝ)
    (hbal : r • n₁+s • n₂+t • n₃ = 0) :
    r • cross n₁ c+s • cross n₂ c+t • cross n₃ a = t • cross n₃ (a-c) := by
  have hsum : cross (r • n₁+s • n₂+t • n₃) c =
      r • cross n₁ c+s • cross n₂ c+t • cross n₃ c := by
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl <;>
      simp only [cross_0,cross_1,cross_2,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] <;> ring
  have hzero : cross (0 : ℝ³) c = 0 := by
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl <;> simp [cross_0,cross_1,cross_2]
  rw [hbal,hzero] at hsum
  have hdiff : cross n₃ (a-c) = cross n₃ a-cross n₃ c := by
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl <;>
      simp only [cross_0,cross_1,cross_2,PiLp.sub_apply] <;> ring
  calc
    _ = (r • cross n₁ c+s • cross n₂ c+t • cross n₃ c)+
        t • (cross n₃ a-cross n₃ c) := by module
    _ = _ := by rw [← hsum,zero_add,hdiff]

/-- If a translation circuit uses the same point on its other edges,
the two remaining endpoint torques are scaled instances of this formula.
Their transverse vectors depend only on the endpoint depths. -/
theorem angularNormal_edgeTorque {w : ℝ³} (hw : w ≠ 0) (e y : ℝ³) :
    angularNormal w (cross (cross e w) y) =
      ⟪y,w⟫ • (e-(⟪e,w⟫/⟪w,w⟫) • w) := by
  have hw' : ⟪w,w⟫ ≠ 0 := (real_inner_self_pos.mpr hw).ne'
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl <;>
    simp only [angularNormal,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] <;>
    field_simp [hw'] <;> simp only [inner3,cross_0,cross_1,cross_2] <;> ring

/-- When the two endpoint depths straddle the common circuit point,
the transverse torques cancel with their positive depth ratio.
The remaining spin row is the edge-direction gap at that level. -/
theorem angular_edgeTorque_pair {w : ℝ³} (hw : w ≠ 0) (a b c : ℝ³) (l : ℝ)
    (hdepth : l*⟪a-c,w⟫+⟪b-c,w⟫ = 0) :
    let e := b-a
    let p := cross (cross e w) (a-c)
    let q := cross (cross e w) (b-c)
    angularNormal w q = (-l) • angularNormal w p ∧
      l*⟪p,w⟫+⟪q,w⟫ = ⟪w,w⟫*⟪e,l • (a-c)+(b-c)⟫ := by
  intro e p q
  constructor
  · change angularNormal w (cross (cross e w) (b-c)) =
      (-l) • angularNormal w (cross (cross e w) (a-c))
    rw [angularNormal_edgeTorque hw,angularNormal_edgeTorque hw,smul_smul,
      show ⟪b-c,w⟫ = -l*⟪a-c,w⟫ by linarith only [hdepth]]
  · have he (y : ℝ³) :
        ⟪cross (cross e w) y,w⟫ = ⟪w,w⟫*⟪e,y⟫-⟪e,w⟫*⟪y,w⟫ := by
      simp only [inner3,cross_0,cross_1,cross_2]
      ring
    change l*⟪cross (cross e w) (a-c),w⟫+⟪cross (cross e w) (b-c),w⟫ = _
    rw [he,he,inner_add_right,real_inner_smul_right]
    linear_combination -⟪e,w⟫*hdepth

/-- Clearing the level parameter makes the split nondegeneracy test
a linear form in the viewing direction. -/
theorem levelGap_ne_zero_iff {k : ℕ} [NeZero k] (X : ZMod k → ℝ³)
    (w : ℝ³) (a c : ZMod k) (hd : ⟪X (a+1)-X a,w⟫ ≠ 0) :
    let E := X (a+1)-X a
    let C := X c-X a
    ⟪levelPoint X w a c-X c,E⟫ ≠ 0 ↔
      ⟪E,E⟫*⟪C,w⟫-⟪C,E⟫*⟪E,w⟫ ≠ 0 := by
  intro E C
  have hv : levelPoint X w a c-X c = (⟪C,w⟫/⟪E,w⟫) • E-C := by
    dsimp only [levelPoint,E,C]
    abel
  have he : ⟪levelPoint X w a c-X c,E⟫*⟪E,w⟫ =
      ⟪E,E⟫*⟪C,w⟫-⟪C,E⟫*⟪E,w⟫ := by
    rw [hv,inner_sub_left,real_inner_smul_left,sub_mul,mul_assoc _ ⟪E,E⟫,
      mul_comm ⟪E,E⟫ ⟪E,w⟫,← mul_assoc,div_mul_cancel₀ _ hd]
    ring
  rw [← he]
  exact ⟨fun h => mul_ne_zero h hd,fun h hz => h (by rw [hz,zero_mul])⟩

end Minimality.Split

namespace Minimality.H29

open H29K1

/-- An interior or boundary cap ray with a strict rim has a small
angular obstruction whenever the Type 29 cap test fails. -/
theorem CapSandwichHole29.rimTorque_small_obstruction {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : CapSandwichHole29 N) {f : ℝ³} (hf : Cap29Foot x f)
    (c : Fin 3 → ℝ) (hc : ∀ i, 0 ≤ c i) {k : ℕ} [NeZero k] (hk : 3 ≤ k)
    (lab : ZMod k → Fin 6) (hinj : Function.Injective lab)
    (hw : cap29Ray x f c ≠ 0)
    (hrim : Split.StrictRimN (capBase29 x) (cap29Ray x f c) lab)
    (hhid : Split.HiddenInTriangles (capBase29 x) (cap29Ray x f c) lab)
    (hn : ∀ i, cross (capBase29 x (lab (i+1)) - capBase29 x (lab i)) (cap29Ray x f c) ≠ 0) :
    ∃ T ⊆ Split.rimTorqueRows (capBase29 x) lab (cap29Ray x f c),
      T.card ≤ 4 ∧ ¬ ∃ ω : ℝ³, ∀ q ∈ T, 0 < ⟪q, ω⟫ := by
  apply Split.torqueRows_small_obstruction
  rintro ⟨ω, hω⟩
  have hfree := Split.freeAt_of_rimSpinCircuits hk (capBase29 x) lab _ ω hw hinj hrim hhid hn
    ((Split.rimTorqueRows_iff _ _ _ _ hn).mp hω)
  rw [image_capBase29] at hfree
  exact h.2 ⟨f, hf, c, hc, hfree⟩

#print axioms CapSandwichHole29.rimTorque_small_obstruction

/-- A cap-arc certificate with no unknown translation or rotation.
Only the view, its rim, and the chosen spin sign enter the test. -/
theorem isRupert_of_capArcAngular {x : Fin 7 → ℝ³} (N : NF29 x) (ho : OB6 x)
    {f : ℝ³} (hf : Cap29Foot x f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin 7) (hj : j = 4 ∨ j = 5)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (lab : ZMod k → Fin 6) (σ : ℝ)
    (hinj : Function.Injective lab)
    (h : let w := capArcView (x 3-f) (x j-f) t
      w ≠ 0 ∧ Split.StrictRimN (capBase29 x) w lab ∧ Split.HiddenInTriangles (capBase29 x) w lab ∧
      (∀ i, cross (capBase29 x (lab (i+1))-capBase29 x (lab i)) w ≠ 0) ∧
      Split.AngularCircuitTest w σ (Split.rimTorqueRows (capBase29 x) lab w)) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨hw,hrim,hhid,hn,hangular⟩ := h
  obtain ⟨ω,_,hω⟩ := (Split.angularCircuitTest_iff hw σ _).1 hangular
  exact isRupert_of_capArcCircuits N ho hf ht j hj hk lab ω hinj
    ⟨hw,hrim,hhid,hn,(Split.rimTorqueRows_iff _ _ _ _ hn).1 hω⟩

/-- Uniform cover for the one-pair sector. With no axial torques,
the spin sign can always be chosen when the pair has a nonzero
combined axial component. -/
theorem isRupert_of_capArcSinglePair {x : Fin 7 → ℝ³} (N : NF29 x) (ho : OB6 x)
    {f : ℝ³} (hf : Cap29Foot x f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin 7) (hj : j = 4 ∨ j = 5)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (lab : ZMod k → Fin 6)
    (hinj : Function.Injective lab) {p q : ℝ³} {l : ℝ} (hl : 0 < l) (ε : ℝ)
    (h : let w := capArcView (x 3-f) (x j-f) t
      let Q := Split.rimTorqueRows (capBase29 x) lab w
      let n := Split.angularNormal w
      w ≠ 0 ∧ Split.StrictRimN (capBase29 x) w lab ∧ Split.HiddenInTriangles (capBase29 x) w lab ∧
      (∀ i, cross (capBase29 x (lab (i+1))-capBase29 x (lab i)) w ≠ 0) ∧
      n p ≠ 0 ∧ n q = (-l) • n p ∧
      (∀ r ∈ Q, r ≠ p → r ≠ q → 0 < ε*Split.det3 (n p) (n r) w) ∧
      (∀ r ∈ Q, n r ≠ 0) ∧ l*⟪p,w⟫+⟪q,w⟫ ≠ 0) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨hw,hrim,hhid,hn,hp,hop,hside,hax,hpair⟩ := h
  let w := capArcView (x 3-f) (x j-f) t
  let σ : ℝ := l*⟪p,w⟫+⟪q,w⟫
  have hσ : 0 < σ*(l*⟪p,w⟫+⟪q,w⟫) := mul_self_pos.mpr hpair
  apply isRupert_of_capArcAngular N ho hf ht j hj hk lab σ hinj
  exact ⟨hw,hrim,hhid,hn,Split.angularCircuitTest_of_singlePair_det hw σ _ hl ε hp hop
    (fun r hr h1 h2 _ => hside r hr h1 h2)
    (fun r hr h0 => False.elim (hax r hr h0)) hσ⟩

set_option maxHeartbeats 800000 in
/-- Direct cap-arc cover by a split antipodal edge and corner.
The geometric guards use only projected orientations and linear forms
in the view. -/
theorem capSandwichClosedFree29_of_arcSplitRows {x : Fin 7 → ℝ³}
    {f : ℝ³} (hf : Cap29Foot x f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin 7) (hj : j = 4 ∨ j = 5)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (lab : ZMod k → Fin 6) (a c : ZMod k) (σ : ℝ)
    (hinj : Function.Injective lab)
    (h : let w := capArcView (x 3-f) (x j-f) t
      let X := fun i => capBase29 x (lab i)
      let E := X (a+1)-X a
      let C := X c-X a
      Split.StrictRimN (capBase29 x) w lab ∧ Split.HiddenInTriangles (capBase29 x) w lab ∧
      Split.SplitRows X w a c σ ∧ ⟪E,w⟫ ≠ 0 ∧
      ⟪E,E⟫*⟪C,w⟫-⟪C,E⟫*⟪E,w⟫ ≠ 0) :
    CapSandwichClosedFree29 x := by
  obtain ⟨hrim,hhid,hrows,hd,hgap⟩ := h
  let w := capArcView (x 3-f) (x j-f) t
  have hgap' := (Split.levelGap_ne_zero_iff (fun i => capBase29 x (lab i)) w a c hd).2 hgap
  have hfree := Split.freeAt_of_splitRows hk (capBase29 x) w lab hinj hrim hhid a c σ hrows hd hgap'
  rw [image_capBase29] at hfree
  exact capSandwichClosedFree29_of_arc hf ht j hj hfree

end Minimality.H29
