module

public import Minimality.Type29.ChamberFiveCover
public import Minimality.RimOrder
public import Minimality.Type29.SparseSignReplay
public import Minimality.Type29.Chamber234Cover
public import Minimality.Type29.ChamberPencilPair
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Affine.Convex
public import Mathlib.Topology.Algebra.Affine
public import Minimality.Type29.ChamberFifthPentagon
public import Minimality.GenericAffineFeas
public import Minimality.Type29.SubPencil
public import Minimality.Type29.CellII41

@[expose] public section

/-! Residual metric bounds on the complementary type 29 shape regions. -/

set_option autoImplicit false
open Finset Filter
open scoped RealInnerProductSpace Topology
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S

namespace Minimality.H29

export Minimality.GenericAffineFeas (PositiveAffineInterval positiveAffineInterval_iff StrictAffinePlane
  strictAffinePlane_iff affine_pos_of_weak_lower)

variable {x : Fin 7 → ℝ³}

private theorem sigma_V (N : NF29 x) : N.sigma.V = -N.V := by
  unfold NF29.V
  change N.h2 * (1 - N.b0 - N.a0) - N.h0 * (1 - N.b2 - N.a2) = _
  ring

/-- The first slope at which the axial view turns facet 023 down. -/
noncomputable def fourth0143LowerSlope (N : NF29 x) : ℝ :=
  let F := s0x_fac29 N.facets
  ⟪F.N 2,x 6-x 4⟫ / ⟪F.N 2,x 3-x 6⟫

/-- A facing that is strict at the lower slope can bound the upper
endpoint only when its slope coefficient is positive. -/
noncomputable def fourth0143FacingCap (r a b : ℝ) : ℝ :=
  if 0 < a then min r (b/a) else r

/-- The upper endpoint of the closed low-P0 0143 facing interval.
The 035 facing gives a finite bound in every normal form. -/
noncomputable def fourth0143UpperSlope (N : NF29 x) : ℝ :=
  let r035 := ((1-N.s)*(1-N.b0-N.h0)-N.t*N.a0) /
    NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  fourth0143FacingCap (fourth0143FacingCap r035 (N.a0+N.s*N.h0) ((1-N.s)*N.h0))
    (-(N.b2+N.t*N.h2)) (N.t*N.h2)

def saturationCovector01465Cycle : ZMod 5 → Fin 7 := ![0,1,4,6,5]
def saturationCovector02465Cycle : ZMod 5 → Fin 7 := ![0,2,4,6,5]

open Chamber234Cert in
/-- For a fixed ray the normalized depth of a scaled corner edge is affine
in the fifth diagonal. The other mixed entries are fixed by saturation. -/
noncomputable def saturationRayDepth (N : NF29 x) (e W C : ℝ)
    (q : Fin 3 → ℝ) (i : Fin 7) : ℝ :=
  let a := scaledEdge N i 6
  a 0 * (q 0 / fourth0143LowerSlope N - e*q 2) +
    a 1 * (q 1 + W*q 2) + a 2 * (-e*q 0 + W*q 1 + C*q 2)

/-- A cut that stays strictly on the safe side of the 234 facing threshold. -/
noncomputable def saturation234CutFactor (N : NF29 x) : ℝ :=
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
  (d+min (N.s/(1-N.s)) (H/N.D234))/2

noncomputable def saturation234Cut (N : NF29 x) (e : ℝ) : ℝ :=
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  saturation234CutFactor N*(d-fourth0143UpperSlope N*e)

/-- A positive constant plus a nonnegative combination of the enclosing
half-plane rows suffices to verify a depth comparison throughout the piece. -/
def SaturationPlanePositive {m : ℕ} (rows : Fin m → Fin 3 → ℝ) (a : Fin 3 → ℝ) : Prop :=
  ∃ w : Fin m → ℝ, (∀ i, 0 ≤ w i) ∧
    (∑ i, w i*rows i 1) = a 1 ∧ (∑ i, w i*rows i 2) = a 2 ∧
    (∑ i, w i*rows i 0) < a 0

/-- A depth row can be certified by scalar sign tests on at most two
enclosure rows. With two independent rows, exchanging them makes the
determinant positive. The one-row case uses a signed nonzero slope. -/
def SaturationPlaneFinitePositive {m : ℕ} (rows : Fin m → Fin 3 → ℝ)
    (a : Fin 3 → ℝ) : Prop :=
  (a 1 = 0 ∧ a 2 = 0 ∧ 0 < a 0) ∨
  (∃ i, ∃ k : Fin 2, ∃ flip : Bool,
    let j : Fin 3 := if k = 0 then 1 else 2
    let sign : ℝ := if flip then -1 else 1
    let d := sign*rows i j
    let u := sign*a j
    0 < d ∧ 0 ≤ u ∧ u*rows i 1 = d*a 1 ∧ u*rows i 2 = d*a 2 ∧
      u*rows i 0 < d*a 0) ∨
  (∃ i j,
    let d := rows i 1*rows j 2-rows i 2*rows j 1
    let u := a 1*rows j 2-a 2*rows j 1
    let v := rows i 1*a 2-rows i 2*a 1
    0 < d ∧ 0 ≤ u ∧ 0 ≤ v ∧ u*rows i 0+v*rows j 0 < d*a 0)

private theorem saturationPlanePositive_of_two {m : ℕ} (rows : Fin m → Fin 3 → ℝ)
    (a : Fin 3 → ℝ) (i j : Fin m) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : u*rows i 1+v*rows j 1 = a 1) (h2 : u*rows i 2+v*rows j 2 = a 2)
    (h0 : u*rows i 0+v*rows j 0 < a 0) :
    SaturationPlanePositive rows a := by
  classical
  let w (k : Fin m) := (if k = i then u else 0)+(if k = j then v else 0)
  have hw (z : Fin 3) : (∑ k, w k * rows k z) = u*rows i z+v*rows j z := by
    simp [w, add_mul, Finset.sum_add_distrib, ite_mul]
  refine ⟨w, fun k => add_nonneg ?_ ?_, (hw 1).trans h1, (hw 2).trans h2, ?_⟩
  · split_ifs <;> first | assumption | exact le_rfl
  · split_ifs <;> first | assumption | exact le_rfl
  · rwa [hw]

theorem SaturationPlaneFinitePositive.sound {m : ℕ} {rows : Fin m → Fin 3 → ℝ}
    {a : Fin 3 → ℝ} (h : SaturationPlaneFinitePositive rows a) :
    SaturationPlanePositive rows a := by
  rcases h with ⟨h1,h2,h0⟩ | ⟨i,k,f,hd,hu,h1,h2,h0⟩ | ⟨i,j,hd,hu,hv,h0⟩
  · refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ?_, ?_⟩
    · simp [h1]
    · simp [h2]
    · simpa using h0
  · let z : Fin 3 := if k = 0 then 1 else 2
    let sign : ℝ := if f then -1 else 1
    let d := sign*rows i z
    let u := sign*a z
    change 0 < d at hd
    change 0 ≤ u at hu
    change u*rows i 1 = d*a 1 at h1
    change u*rows i 2 = d*a 2 at h2
    change u*rows i 0 < d*a 0 at h0
    refine saturationPlanePositive_of_two rows a i i (u/d) 0 (div_nonneg hu hd.le)
      le_rfl ?_ ?_ ?_
    · rw [zero_mul,add_zero,div_mul_eq_mul_div, div_eq_iff hd.ne']
      rw [mul_comm (a 1) d]
      exact h1
    · rw [zero_mul,add_zero,div_mul_eq_mul_div, div_eq_iff hd.ne']
      rw [mul_comm (a 2) d]
      exact h2
    · rw [zero_mul,add_zero,div_mul_eq_mul_div,div_lt_iff₀ hd]
      linarith only [h0]
  · let d := rows i 1*rows j 2-rows i 2*rows j 1
    let u := a 1*rows j 2-a 2*rows j 1
    let v := rows i 1*a 2-rows i 2*a 1
    change 0 < d at hd
    change 0 ≤ u at hu
    change 0 ≤ v at hv
    change u*rows i 0+v*rows j 0 < d*a 0 at h0
    refine saturationPlanePositive_of_two rows a i j (u/d) (v/d)
      (div_nonneg hu hd.le) (div_nonneg hv hd.le) ?_ ?_ ?_
    · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hd.ne']
      dsimp [u,v,d]
      ring
    · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff hd.ne']
      dsimp [u,v,d]
      ring
    · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_lt_iff₀ hd]
      linarith only [h0]

/-- Metric-plane coefficients of a signed rim depth difference. -/
noncomputable def saturationPlaneComparison (N : NF29 x) (q : Fin 3 → ℝ)
    (i j : Fin 7) : Fin 3 → ℝ :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let r := fourth0143UpperSlope N
  let f := fun e C =>
    saturationRayDepth N e (-d+r*e) C q j-saturationRayDepth N e (-d+r*e) C q i
  ![f 0 0,f 1 0-f 0 0,f 0 1-f 0 0]

/-- The quadratic minimum of the lower 24 depth gap on the reference
boundary ray determines the additional Schur tangent. -/
noncomputable def saturationLower24TangentPoint (N : NF29 x) : ℝ :=
  let K := N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let r := fourth0143UpperSlope N
  let H := (1-N.t)*(1-N.a2-N.h2)-N.s*N.b2
  let v := max ((1-N.s)/N.s) (N.D234/H)
  let a := saturationPlaneComparison N ![0,-1,-v] 2 4
  let Q := r^2+fourth0143LowerSlope N
  (2*d*r*a 2-a 1)/(2*(a 2*Q))

/-- An enclosing polygon for either side of the affine cut. Use both the
zero tangent and a shape-dependent Schur tangent on the lower piece. -/
noncomputable def saturationPlaneRows (N : NF29 x) (upper : Bool) : Fin 8 → Fin 3 → ℝ :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let D := NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/(N.t*(N.h0-1)+p)
  let r := fourth0143UpperSlope N
  let S := N.s+N.t-1
  let cut := saturation234Cut N
  let sign : ℝ := if upper then -1 else 1
  let Q := r^2+fourth0143LowerSlope N
  let z := saturationLower24TangentPoint N
  let extra : Fin 3 → ℝ := if upper then ![0,0,1] else ![-d^2+Q*z^2,2*d*r-2*Q*z,1]
  ![![0,1,0], ![d,-r,0], extra, ![-d^2,2*d*r,1],
    ![-D*d,D*r-S*(N.h0-1),p], ![(N.s-D)*d,(D-N.s)*r-S*N.h0,p-N.t],
    ![N.s*d,-N.s*r,N.s-1], ![sign*cut 0,sign*(cut 1-cut 0),-sign]]

/-- Sufficient strict depth orders sampled on the lower saturation piece. -/
def SaturationLowerOrders (R : Fin 7 → Fin 7 → Prop) : Prop :=
  (R 0 5 ∧ R 2 4 ∧ R 4 6) ∨
  (R 2 4 ∧ R 4 6 ∧ R 6 5)

private theorem SaturationLowerOrders.blocks (R : Fin 7 → Fin 7 → Prop)
    (trans : ∀ {i j k}, R i j → R j k → R i k)
    (h : SaturationLowerOrders R) (i : Fin 5) (flip : Bool) :
    let a := fun j => saturationCovector02465Cycle
      (fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
    ∃ (front back : Fin 2), R (a (if front = 0 then 0 else 2))
      (a (if back = 0 then 1 else 3)) := by
  rcases h with ⟨h05,h24,h46⟩ | ⟨h24,h46,h65⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,(trans h24 h46)⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,h46⟩
    · exact ⟨0,0,h24⟩
    · exact ⟨0,1,h46⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨1,1,(trans h46 h65)⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,1,(trans h24 h46)⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,1,h46⟩
    · exact ⟨0,0,h24⟩
    · exact ⟨0,1,h46⟩

/-- Sufficient strict depth orders sampled on the upper saturation piece. -/
def SaturationUpperOrders (R : Fin 7 → Fin 7 → Prop) : Prop :=
  (R 0 5 ∧ R 1 4 ∧ R 5 6) ∨
  (R 0 5 ∧ R 1 4 ∧ R 4 6)

private theorem SaturationUpperOrders.blocks (R : Fin 7 → Fin 7 → Prop)
    (trans : ∀ {i j k}, R i j → R j k → R i k)
    (h : SaturationUpperOrders R) (i : Fin 5) (flip : Bool) :
    let a := fun j => saturationCovector01465Cycle
      (fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
    ∃ (front back : Fin 2), R (a (if front = 0 then 0 else 2))
      (a (if back = 0 then 1 else 3)) := by
  rcases h with ⟨h05,h14,h56⟩ | ⟨h05,h14,h46⟩
  · fin_cases i <;> cases flip
    · exact ⟨0,1,(trans h05 h56)⟩
    · exact ⟨0,1,h14⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,h14⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨1,1,h56⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨1,1,h56⟩
    · exact ⟨0,0,h14⟩
    · exact ⟨1,1,h56⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨0,1,h14⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,h14⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,(trans h14 h46)⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,h46⟩
    · exact ⟨0,0,h14⟩
    · exact ⟨0,1,h46⟩

private theorem SaturationPlanePositive.add_row {m : ℕ} {rows : Fin m → Fin 3 → ℝ}
    {a : Fin 3 → ℝ} (h : SaturationPlanePositive rows a) (i : Fin m) (u : ℝ) (hu : 0 ≤ u) :
    SaturationPlanePositive rows (a+u • rows i) := by
  classical
  obtain ⟨w,hw,h1,h2,h0⟩ := h
  let w' (j : Fin m) := w j + if j=i then u else 0
  have he (k : Fin 3) : ∑ j, w' j*rows j k = (∑ j, w j*rows j k)+u*rows i k := by
    simp [w',add_mul,Finset.sum_add_distrib,ite_mul]
  refine ⟨w',fun j => add_nonneg (hw j) (by split_ifs <;> first | exact hu | exact le_rfl),?_,?_,?_⟩
  · rw [he]; exact congrArg (·+u*rows i 1) h1
  · rw [he]; exact congrArg (·+u*rows i 2) h2
  · rw [he]; exact add_lt_add_left h0 _

/-- The coupling cap is a nonnegative combination of the two bounding
depth rows. These three coefficients are independent of the cut. -/
private theorem saturationPlaneRows_cap (N : NF29 x) (upper : Bool) :
    let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
    let K := N.t*(N.h0-1)+p
    let F := N.s*N.b0-N.t*N.a0
    let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
    let r := fourth0143UpperSlope N
    let S := N.s+N.t-1
    let R := saturationPlaneRows N upper
    p • R 5+(N.t-p) • R 4 = ![S*F*d,-S*(K+r*F),0] := by
  intro p K F d r S R
  ext i
  fin_cases i <;> norm_num [R,saturationPlaneRows,Matrix.cons_val,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  all_goals dsimp [S,F,K,p,r,d,NF29.D035_sp,NF29.P0_sp]; ring

/-- An affine comparison is positive throughout the polygon if its
length coefficient can be removed by a nonnegative multiple of one
enclosure row and the remaining affine function is positive at both
coupling endpoints. -/
theorem saturationPlanePositive_of_couplingEndpoints (N : NF29 x) (upper : Bool)
    (a : Fin 3 → ℝ) (j : Fin 8) (u : ℝ)
    (hp0 : 0 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hh : 1 < N.h0) (hb : 0 < N.b0) (hr : 0 ≤ fourth0143UpperSlope N)
    (hu : 0 ≤ u)
    (h2 : a 2 = u*saturationPlaneRows N upper j 2)
    (h0 : 0 < a 0-u*saturationPlaneRows N upper j 0)
    (hend : let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
      let K := N.t*(N.h0-1)+p
      let F := N.s*N.b0-N.t*N.a0
      let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
      let r := fourth0143UpperSlope N
      let R := saturationPlaneRows N upper
      0 < a 0-u*R j 0+(a 1-u*R j 1)*(F*d/(K+r*F))) :
    SaturationPlanePositive (saturationPlaneRows N upper) a := by
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let F := N.s*N.b0-N.t*N.a0
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let r := fourth0143UpperSlope N
  let S := N.s+N.t-1
  let G := K+r*F
  let R := saturationPlaneRows N upper
  let b := a-u • R j
  have hK : 0 < K := add_pos (mul_pos N.ht (sub_pos.mpr hh)) hp0
  have hF : 0 < F := sub_pos.mpr ((mul_neg_of_pos_of_neg N.ht N.ha0).trans (mul_pos N.hs hb))
  have hSG : 0 < S*G := mul_pos (sub_pos.mpr N.hst)
    (add_pos_of_pos_of_nonneg hK (mul_nonneg hr hF.le))
  have he : b 2 = 0 := sub_eq_zero.mpr h2
  have hc : 0 < b 0 := h0
  have hE : 0 < b 0+b 1*(F*d/G) := hend
  have H : SaturationPlanePositive R b := by
    by_cases h : 0 ≤ b 1
    · refine saturationPlanePositive_of_two R b 0 0 (b 1) 0 h le_rfl ?_ ?_ ?_
      · change b 1*1+0*1 = b 1
        ring
      · change b 1*0+0*0 = b 2
        simp [he]
      · change b 1*0+0*0 < b 0
        simpa using hc
    · let v := -(b 1)/(S*G)
      have hv : 0 ≤ v := div_nonneg (neg_nonneg.mpr (le_of_not_ge h)) hSG.le
      have hvg : v*(S*G) = -(b 1) := div_mul_cancel₀ _ hSG.ne'
      have hhcap : p • R 5+(N.t-p) • R 4 = ![S*F*d,-S*G,0] :=
        saturationPlaneRows_cap N upper
      have hsum (i : Fin 3) : (v*p)*R 5 i+(v*(N.t-p))*R 4 i =
          v*(![S*F*d,-S*G,0] : Fin 3 → ℝ) i := by
        have hv' := congrFun hhcap i
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hv'
        linear_combination v*hv'
      refine saturationPlanePositive_of_two R b 5 4 _ _ (mul_nonneg hv hp0.le)
        (mul_nonneg hv (sub_nonneg.mpr hp.le)) ?_ ?_ ?_
      · rw [hsum]
        change v*(-S*G) = b 1
        linear_combination -hvg
      · rw [hsum]
        change v*0 = b 2
        simp [he]
      · rw [hsum]
        change v*(S*F*d) < b 0
        have hG : 0 < G := add_pos_of_pos_of_nonneg hK (mul_nonneg hr hF.le)
        have hid : v*(S*F*d) = -(b 1)*(F*d/G) := by
          apply mul_left_cancel₀ hG.ne'
          have hdiv : (F*d/G)*G = F*d := div_mul_cancel₀ _ hG.ne'
          linear_combination F*d*hvg+b 1*hdiv
        rw [hid]
        linarith only [hE]
  have hsum := H.add_row j u hu
  have heq : b+u • R j = a := sub_add_cancel _ _
  exact heq ▸ hsum

/-- Check a comparison at both coupling endpoints on one enclosing
length line. The ratio of length coefficients fixes its multiplier. -/
def SaturationPlaneEndpointPositive (N : NF29 x) (upper : Bool)
    (a : Fin 3 → ℝ) (j : Fin 8) : Prop :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let F := N.s*N.b0-N.t*N.a0
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let E := F*d/(K+fourth0143UpperSlope N*F)
  let row := saturationPlaneRows N upper j
  let u := a 2/row 2
  row 2 ≠ 0 ∧ 0 ≤ u ∧ 0 < a 0-u*row 0 ∧
    0 < a 0-u*row 0+(a 1-u*row 1)*E

theorem SaturationPlaneEndpointPositive.sound {N : NF29 x} {upper : Bool}
    {a : Fin 3 → ℝ} {j : Fin 8} (h : SaturationPlaneEndpointPositive N upper a j)
    (hp0 : 0 < NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)
    (hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (hh : 1 < N.h0) (hb : 0 < N.b0) (hr : 0 ≤ fourth0143UpperSlope N) :
    SaturationPlanePositive (saturationPlaneRows N upper) a := by
  obtain ⟨hn,hu,h0,hE⟩ := h
  exact saturationPlanePositive_of_couplingEndpoints N upper a j _ hp0 hp hh hb hr
    hu (div_mul_cancel₀ _ hn).symm h0 hE

/-- The three linear tests for one endpoint comparison: the sign of the
length multiplier and the two endpoint values. -/
noncomputable def saturationEndpointValues (N : NF29 x) (upper : Bool)
    (a : Fin 3 → ℝ) (j : Fin 8) : Fin 3 → ℝ :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let F := N.s*N.b0-N.t*N.a0
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let E := F*d/(K+fourth0143UpperSlope N*F)
  let row := saturationPlaneRows N upper j
  let u := a 2/row 2
  ![u,a 0-u*row 0,a 0-u*row 0+(a 1-u*row 1)*E]

def saturationRayUp (upper : Bool) : Finset (Fin 9) :=
  if upper then {0,2,3,4,6,7,8} else {2,3,6,7,8}

noncomputable def saturationRayUpper05Line (N : NF29 x) : Fin 8 := by
  classical
  exact if N.s+N.t-1 ≤ NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t then 7 else 6

open Chamber234Cert in
/-- Signed facings, ray coefficient bounds, and depth endpoint tests
for the normalized ray on one side of the saturation cut. -/
noncomputable def saturationRayLinearValue (N : NF29 x) (upper : Bool)
    (q : Fin 3 → ℝ) : Fin 9 ⊕ Fin 9 → ℝ :=
  let p := NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t
  let K := N.t*(N.h0-1)+p
  let F := N.s*N.b0-N.t*N.a0
  let d := ((1-N.t)*(-N.a0)-N.s*N.b0)/K
  let M := saturation234CutFactor N
  Sum.elim (fun i =>
    (if i ∈ saturationRayUp upper then 1 else -1) *
      ⟪(s0x_fac29 N.facets).N i,chamberCornerVector x q⟫)
    (if upper then
      let a := saturationEndpointValues N true (saturationPlaneComparison N q 0 5) (saturationRayUpper05Line N)
      let b := saturationEndpointValues N true (saturationPlaneComparison N q 1 4) 7
      ![q 0,-q 2,q 1-M*q 2,a 0,a 1,a 2,b 0,b 1,b 2]
     else
      let a := saturationEndpointValues N false (saturationPlaneComparison N q 2 4) 3
      ![q 0,-q 2,d*q 2-q 1,M*q 2-q 1-F*q 0/K,a 0,a 1,a 2,1,1])

open Chamber234Cert in
private theorem saturationEndpointValues_rayAffine (N : NF29 x) (upper : Bool)
    (i j : Fin 7) (k : Fin 8) (z : Fin 3) (u v : ℝ) :
    let f := fun a b => saturationEndpointValues N upper
      (saturationPlaneComparison N ![a,-1,b] i j) k z
    f u v = f 0 0+u*(f 1 0-f 0 0)+v*(f 0 1-f 0 0) := by
  fin_cases z <;> norm_num [saturationEndpointValues,saturationPlaneComparison,
    saturationRayDepth,Matrix.cons_val] <;> ring

open Chamber234Cert in
private theorem saturationRayLinearValue_affine (N : NF29 x) (upper : Bool)
    (i : Fin 9 ⊕ Fin 9) (u v : ℝ) :
    let f := fun a b => saturationRayLinearValue N upper ![a,-1,b] i
    f u v = f 0 0+u*(f 1 0-f 0 0)+v*(f 0 1-f 0 0) := by
  rcases i with i | i
  · simp only [saturationRayLinearValue,Sum.elim_inl,chamberCornerVector,Matrix.cons_val,
      inner_add_right,real_inner_smul_right]
    ring
  · cases upper <;> fin_cases i <;>
      norm_num [saturationRayLinearValue,Matrix.cons_val] <;>
      first | exact saturationEndpointValues_rayAffine N _ _ _ _ _ u v | ring

/-- A finite test for a ray with corner coordinates `(u,-1,v)`.
The two-variable strict feasibility predicate contains only comparisons
of coefficients. -/
def SaturationRayAffineFeasible (N : NF29 x) (upper : Bool) : Prop :=
  let f := fun a b => saturationRayLinearValue N upper ![a,-1,b]
  StrictAffinePlane (fun i => f 1 0 i-f 0 0 i) (fun i => f 0 1 i-f 0 0 i) (f 0 0)

theorem saturationRayAffineFeasible_iff (N : NF29 x) (upper : Bool) :
    SaturationRayAffineFeasible N upper ↔
      ∃ u v : ℝ, ∀ i, 0 < saturationRayLinearValue N upper ![u,-1,v] i := by
  unfold SaturationRayAffineFeasible
  rw [strictAffinePlane_iff]
  constructor <;> rintro ⟨u,v,h⟩ <;> refine ⟨u,v,fun i => ?_⟩
  · have he := saturationRayLinearValue_affine N upper i u v
    dsimp only at he
    rw [he]
    exact h i
  · have he := saturationRayLinearValue_affine N upper i u v
    dsimp only at he
    exact he ▸ h i

/-- The lower ray can be found on the boundary `q 0 = 0` and
perturbed inward. Only identically vanishing rows with positive
inward derivative are removed in this one-variable test. -/
def SaturationRayLowerBoundary (N : NF29 x) : Prop :=
  let f := fun a b => saturationRayLinearValue N false ![a,-1,b]
  Minimality.GenericAffineFeas.PositiveAffineBoundary
    (fun i => f 1 0 i-f 0 0 i) (fun i => -(f 0 1 i-f 0 0 i)) (f 0 0)

theorem SaturationRayLowerBoundary.sound {N : NF29 x} (h : SaturationRayLowerBoundary N) :
    SaturationRayAffineFeasible N false := by
  obtain ⟨u,_,v,_,hv⟩ := Minimality.GenericAffineFeas.PositiveAffineBoundary.exists_pos h
  refine (saturationRayAffineFeasible_iff N false).2 ⟨u,-v,fun i => ?_⟩
  have he := saturationRayLinearValue_affine N false i u (-v)
  dsimp only at he
  rw [he]
  simpa only [mul_neg,neg_mul] using hv i

/-- Given the 46 rise, six two-comparison tests exhaust the robust
02465 depth orders. -/
def SaturationLower46Orders (R : Fin 7 → Fin 7 → Prop) : Prop :=
  (R 0 2 ∧ R 2 4) ∨ (R 0 5 ∧ R 2 0) ∨ (R 0 5 ∧ R 2 4) ∨
  (R 2 0 ∧ R 6 5) ∨ (R 2 4 ∧ R 6 5) ∨ (R 6 5 ∧ R 5 0)

private theorem SaturationLower46Orders.blocks (R : Fin 7 → Fin 7 → Prop)
    (trans : ∀ {i j k}, R i j → R j k → R i k)
    (h46 : R 4 6) (h : SaturationLower46Orders R) (i : Fin 5) (flip : Bool) :
    let a := fun j => saturationCovector02465Cycle
      (fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
    ∃ front back : Fin 2, R (a (if front = 0 then 0 else 2))
      (a (if back = 0 then 1 else 3)) := by
  rcases h with ⟨h02,h24⟩ | ⟨h05,h20⟩ | ⟨h05,h24⟩ | ⟨h20,h65⟩ | ⟨h24,h65⟩ | ⟨h65,h50⟩
  · fin_cases i <;> cases flip
    · exact ⟨0,0,h02⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨0,0,h02⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨0,0,h02⟩
    · exact ⟨0,1,(trans h24 h46)⟩
    · exact ⟨0,0,(trans h02 h24)⟩
    · exact ⟨0,1,h46⟩
    · exact ⟨0,0,h24⟩
    · exact ⟨0,1,h46⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨0,0,h20⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,0,h20⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,0,h20⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,h46⟩
    · exact ⟨0,1,(trans h20 h05)⟩
    · exact ⟨0,1,h46⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,(trans h24 h46)⟩
    · exact ⟨0,1,h05⟩
    · exact ⟨0,1,h46⟩
    · exact ⟨0,0,h24⟩
    · exact ⟨0,1,h46⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨0,0,h20⟩
    · exact ⟨1,1,(trans h46 h65)⟩
    · exact ⟨0,0,h20⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,0,h20⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,1,h46⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,1,h46⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨1,1,(trans h46 h65)⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,1,(trans h24 h46)⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,1,h46⟩
    · exact ⟨0,0,h24⟩
    · exact ⟨0,1,h46⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨1,0,(trans h65 h50)⟩
    · exact ⟨1,1,(trans h46 h65)⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,0,(trans (trans h46 h65) h50)⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,1,h46⟩

/-- Strict comparison pairs on 02465 when vertex 5 precedes 0. -/
def SaturationLower50Orders (R : Fin 7 → Fin 7 → Prop) : Prop :=
  (R 4 6 ∧ R 6 5) ∨ (R 4 2 ∧ R 6 4) ∨ (R 4 2 ∧ R 6 5) ∨
  (R 6 4 ∧ R 0 2) ∨ (R 6 5 ∧ R 0 2) ∨ (R 0 2 ∧ R 2 4)

private theorem SaturationLower50Orders.blocks (R : Fin 7 → Fin 7 → Prop)
    (trans : ∀ {i j k}, R i j → R j k → R i k)
    (h50 : R 5 0) (h : SaturationLower50Orders R) (i : Fin 5) (flip : Bool) :
    let a := fun j => saturationCovector02465Cycle
      (fifthPentagonQuartet i (if flip then (![1,0,3,2] : Fin 4 → Fin 4) j else j))
    ∃ front back : Fin 2, R (a (if front = 0 then 0 else 2))
      (a (if back = 0 then 1 else 3)) := by
  rcases h with ⟨h46,h65⟩ | ⟨h42,h64⟩ | ⟨h42,h65⟩ | ⟨h64,h02⟩ | ⟨h65,h02⟩ | ⟨h02,h24⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,1,h46⟩
    · exact ⟨1,0,(trans h65 h50)⟩
    · exact ⟨1,1,(trans h46 h65)⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,0,(trans (trans h46 h65) h50)⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,1,h46⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,0,h42⟩
    · exact ⟨1,1,h64⟩
    · exact ⟨1,0,h42⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,0,(trans h64 h42)⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,0,h64⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,0,h64⟩
    · exact ⟨0,0,h42⟩
  · fin_cases i <;> cases flip
    · exact ⟨1,0,h42⟩
    · exact ⟨1,0,(trans h65 h50)⟩
    · exact ⟨1,0,h42⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨0,0,h42⟩
  · fin_cases i <;> cases flip
    · exact ⟨0,0,h02⟩
    · exact ⟨1,1,h64⟩
    · exact ⟨0,0,h02⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨0,0,h02⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,0,h64⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,0,h64⟩
    · exact ⟨1,0,(trans h50 h02)⟩
  · fin_cases i <;> cases flip
    · exact ⟨0,0,h02⟩
    · exact ⟨1,0,(trans h65 h50)⟩
    · exact ⟨0,0,h02⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨0,0,h02⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨1,1,h65⟩
    · exact ⟨1,0,(trans h50 h02)⟩
  · fin_cases i <;> cases flip
    · exact ⟨0,0,h02⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨0,0,h02⟩
    · exact ⟨0,1,h24⟩
    · exact ⟨0,0,h02⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨0,0,(trans h02 h24)⟩
    · exact ⟨1,0,h50⟩
    · exact ⟨0,0,h24⟩
    · exact ⟨1,0,(trans h50 h02)⟩

end Minimality.H29
