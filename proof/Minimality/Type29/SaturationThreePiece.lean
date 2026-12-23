module

public import Minimality.Type29.ChamberResidual

@[expose] public section

open Finset Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S
open scoped RealInnerProductSpace

namespace Minimality.H29
noncomputable section
set_option maxHeartbeats 4000000

variable {x : Fin 7 → ℝ³}

/-- The exact projected 035 witness where the dedicated lower 24 order fails. -/
def SaturationThreePieceWitness (N : NF29 x) : Prop :=
N.a0 = (-1348197463 / 500000000) ∧
  N.b0 = (83854391 / 50000000) ∧
  N.h0 = (1851803643 / 1000000000) ∧
  N.a2 = (-2142329582588192581104235682528630831078239278104503 / 8919346441651469858681100483197259641378491500000000) ∧
  N.b2 = (-7626399 / 250000000) ∧
  N.h2 = (1212412877 / 1000000000) ∧
  N.s = (95088951 / 100000000) ∧
  N.t = (85470733 / 1000000000)

private def a0 : ℝ := (-1348197463 / 500000000)
private def b0 : ℝ := (83854391 / 50000000)
private def h0 : ℝ := (1851803643 / 1000000000)
private def a2 : ℝ := (-2142329582588192581104235682528630831078239278104503 / 8919346441651469858681100483197259641378491500000000)
private def b2 : ℝ := (-7626399 / 250000000)
private def h2 : ℝ := (1212412877 / 1000000000)
private def s : ℝ := (95088951 / 100000000)
private def t : ℝ := (85470733 / 1000000000)

private def p : ℝ := NF29.P0_sp a0 b0 h0 s t
private def D : ℝ := NF29.D035_sp a0 b0 h0 s t
private def K : ℝ := t*(h0-1)+p
private def d : ℝ := ((1-t)*(-a0)-s*b0)/K
private def r : ℝ := ((1-s)*(1-b0-h0)-t*a0)/D
private def l : ℝ := K*r/(K+b0)
private def E : ℝ := d/r
private def S : ℝ := s+t-1
private def W (e : ℝ) : ℝ := -d+r*e
private def cut (e : ℝ) : ℝ := -d*W e
private def tangent (z e : ℝ) : ℝ :=
  d^2-2*d*r*e+(r^2+l)*(2*z*e-z^2)

private def enclosure (lo hi e C : ℝ) : Prop :=
  lo ≤ e ∧ e ≤ hi ∧ 0 ≤ C ∧ C ≤ s*d/(1-s) ∧
  (S*(h0-1)*e-D*W e)/p ≤ C ∧
  C ≤ (-S*h0*e+(D-s)*W e)/(t-p) ∧ C ≤ -s*W e/(1-s) ∧
  tangent lo e ≤ C ∧ tangent ((lo+hi)/2) e ≤ C ∧ tangent hi e ≤ C

private theorem tangent_le (e z C : ℝ) (h : (W e)^2+l*e^2 < C) :
    tangent z e ≤ C := by
  have hQ : 0 ≤ r^2+l := by norm_num [r,l,K,p,D,a0,b0,h0,s,t,NF29.P0_sp,NF29.D035_sp]
  dsimp only [tangent,W] at *
  nlinarith only [h,mul_nonneg hQ (sq_nonneg (e-z))]

private theorem lowerSlope_shape (N : NF29 x) :
    fourth0143LowerSlope N = ((1-N.s)*N.dG4-N.t*N.dG)/N.D023 := by
  let F := s0x_fac29 N.facets
  have hu : ⟪F.N 2,x 3-x 6⟫ = N.D023*N.D^2 := by
    rw [← F.hN]
    change N.f023.f (x 3)-N.f023.f (x 6) = _
    dsimp only [NF29.f023,Face16.ofPoly,NF29.D023,NF29.D02,NF29.dG,NF29.dG4]
    nf29_simp N
    simp only [det3c,NF29.D]
    ring
  change ⟪F.N 2,x 6-x 4⟫/⟪F.N 2,x 3-x 6⟫ = _
  rw [(fourthEdge_reverse_facing_values N).2.2.2,hu]
  exact mul_div_mul_right _ _ (sq_pos_of_ne_zero N.hD).ne'

private theorem slopes (N : NF29 x) (hw : SaturationThreePieceWitness N) :
    fourth0143UpperSlope N = r ∧ fourth0143LowerSlope N = l := by
  obtain ⟨ha,hb,hh,hc,hj,hk,hs,ht⟩ := hw
  constructor
  · norm_num [fourth0143UpperSlope,fourth0143FacingCap,ha,hb,hh,hj,hk,hs,ht,
      r,D,a0,b0,h0,b2,h2,s,t,NF29.D035_sp,min_def]
  · rw [lowerSlope_shape]
    norm_num [NF29.D023,NF29.D02,NF29.dG4,NF29.dG,ha,hb,hh,hc,hj,hk,hs,ht,
      l,K,r,p,D,a0,b0,h0,a2,b2,h2,s,t,NF29.P0_sp,NF29.D035_sp]

private def ray0 : Fin 3 → ℝ := ![(1),(-4390284276317593 / 4503599627370496),(-1)]

private theorem facets0 (N : NF29 x) (hw : SaturationThreePieceWitness N) :
    CellAt (s0x_fac29 N.facets) {0,2,3,4,6,7,8} {1,5} (chamberCornerVector x ray0) := by
  obtain ⟨ha,hb,hh,hc,hj,hk,hs,ht⟩ := hw
  let F := s0x_fac29 N.facets
  have hf (i : Fin 9) : ⟪F.N i,chamberCornerVector x ray0⟫ =
      ray0 0*(F.f i (x 3)-F.f i (x 6))+ray0 1*(F.f i (x 4)-F.f i (x 6))+
        ray0 2*(F.f i (x 5)-F.f i (x 6)) := by
    simp only [chamberCornerVector,inner_add_right,real_inner_smul_right,← F.hN]
  have hD : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  constructor <;> intro j hj' <;> fin_cases j <;>
    (try (exfalso; exact (by decide : ¬ (_ ∈ _)) hj')) <;> rw [hf]
  all_goals
    dsimp only [F,s0x_fac29,NF29.facets,Matrix.cons_val,Fin.isValue,Fin.zero_eta,Fin.reduceFinMk,
      NF29.f012,NF29.f015,NF29.f023,NF29.f035,NF29.f124,NF29.f1456,NF29.f234,
      NF29.f346,NF29.f356,Face16.ofPoly]
    nf29_simp N
    norm_num [ray0,Matrix.cons_val,ha,hb,hh,hc,hj,hk,hs,ht,det3c,NF29.D]
    dsimp only [NF29.D] at hD
    nlinarith only [hD]

private theorem band0 (N : NF29 x) (hw : SaturationThreePieceWitness N) (e C : ℝ)
    (hm : enclosure 0 (E/2) e C) :
    SaturationRayBand N saturationCovector01465Cycle {0,2,3,4,6,7,8} {1,5} e (W e) C C := by
  obtain ⟨hr,hl⟩ := slopes N hw
  obtain ⟨ha,hb,hh,hc,hj,hk,hs,ht⟩ := hw
  refine ⟨ray0,facets0 N ⟨ha,hb,hh,hc,hj,hk,hs,ht⟩,?_⟩
  intro j flip
  have atC {c : ℝ} (h : c ∈ ({C,C} : Set ℝ)) : c = C := by simpa using h
  -- Normalise the enclosure once, not in each of the ten goals.
  obtain ⟨hlo,hhi,hnonneg,hlimit,h03,h01,h51,hq0,hq1,hq2⟩ := hm
  norm_num [saturationRayDepth,Chamber234Cert.scaledEdge,Chamber234Cert.scaledVertex,
      Pi.sub_apply,ray0, saturationCovector01465Cycle, fifthPentagonQuartet,Matrix.cons_val,hl,ha,hb,hh,hc,hj,hk,hs,ht,r,l,E,d,K,p,D,S,W,cut,tangent,NF29.P0_sp,NF29.P2_sp,NF29.D035_sp,NF29.D234,NF29.S_sp,a0,b0,h0,a2,b2,h2,s,t] at hlo hhi hnonneg hlimit h03 h01 h51 hq0 hq1 hq2
  ring_nf at hlo hhi hnonneg hlimit h03 h01 h51 hq0 hq1 hq2
  fin_cases j <;> cases flip
  on_goal 1 => refine ⟨0,0,fun c hc' => ?_⟩
  on_goal 2 => refine ⟨1,1,fun c hc' => ?_⟩
  on_goal 3 => refine ⟨0,0,fun c hc' => ?_⟩
  on_goal 4 => refine ⟨1,1,fun c hc' => ?_⟩
  on_goal 5 => refine ⟨0,0,fun c hc' => ?_⟩
  on_goal 6 => refine ⟨1,1,fun c hc' => ?_⟩
  on_goal 7 => refine ⟨1,0,fun c hc' => ?_⟩
  on_goal 8 => refine ⟨1,1,fun c hc' => ?_⟩
  on_goal 9 => refine ⟨1,0,fun c hc' => ?_⟩
  on_goal 10 => refine ⟨1,1,fun c hc' => ?_⟩
  all_goals
    rw [atC hc']
    norm_num [saturationRayDepth,Chamber234Cert.scaledEdge,Chamber234Cert.scaledVertex,
      Pi.sub_apply,ray0, saturationCovector01465Cycle, fifthPentagonQuartet,Matrix.cons_val,hl,ha,hb,hh,hc,hj,hk,hs,ht,r,l,E,d,K,p,D,S,W,cut,tangent,NF29.P0_sp,NF29.P2_sp,NF29.D035_sp,NF29.D234,NF29.S_sp,a0,b0,h0,a2,b2,h2,s,t]
    ring_nf
    linarith only [hlo,hhi,hnonneg,hlimit,h03,h01,h51,hq0,hq1,hq2]

private def ray1 : Fin 3 → ℝ := ![(31721626777513 / 2251799813685248),(-1),(-732711785238623 / 9007199254740992)]

private theorem facets1 (N : NF29 x) (hw : SaturationThreePieceWitness N) :
    CellAt (s0x_fac29 N.facets) {2,3,6,7,8} {0,1,4,5} (chamberCornerVector x ray1) := by
  obtain ⟨ha,hb,hh,hc,hj,hk,hs,ht⟩ := hw
  let F := s0x_fac29 N.facets
  have hf (i : Fin 9) : ⟪F.N i,chamberCornerVector x ray1⟫ =
      ray1 0*(F.f i (x 3)-F.f i (x 6))+ray1 1*(F.f i (x 4)-F.f i (x 6))+
        ray1 2*(F.f i (x 5)-F.f i (x 6)) := by
    simp only [chamberCornerVector,inner_add_right,real_inner_smul_right,← F.hN]
  have hD : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  constructor <;> intro j hj' <;> fin_cases j <;>
    (try (exfalso; exact (by decide : ¬ (_ ∈ _)) hj')) <;> rw [hf]
  all_goals
    dsimp only [F,s0x_fac29,NF29.facets,Matrix.cons_val,Fin.isValue,Fin.zero_eta,Fin.reduceFinMk,
      NF29.f012,NF29.f015,NF29.f023,NF29.f035,NF29.f124,NF29.f1456,NF29.f234,
      NF29.f346,NF29.f356,Face16.ofPoly]
    nf29_simp N
    norm_num [ray1,Matrix.cons_val,ha,hb,hh,hc,hj,hk,hs,ht,det3c,NF29.D]
    dsimp only [NF29.D] at hD
    nlinarith only [hD]

private theorem band1 (N : NF29 x) (hw : SaturationThreePieceWitness N) (e C : ℝ)
    (hm : enclosure (E/2) E e C) (hcoup : C ≤ cut e) :
    SaturationRayBand N saturationCovector02465Cycle {2,3,6,7,8} {0,1,4,5} e (W e) C C := by
  obtain ⟨hr,hl⟩ := slopes N hw
  obtain ⟨ha,hb,hh,hc,hj,hk,hs,ht⟩ := hw
  refine ⟨ray1,facets1 N ⟨ha,hb,hh,hc,hj,hk,hs,ht⟩,?_⟩
  intro j flip
  have atC {c : ℝ} (h : c ∈ ({C,C} : Set ℝ)) : c = C := by simpa using h
  -- Normalise the enclosure once, not in each of the ten goals.
  obtain ⟨hlo,hhi,hnonneg,hlimit,h03,h01,h51,hq0,hq1,hq2⟩ := hm
  norm_num [saturationRayDepth,Chamber234Cert.scaledEdge,Chamber234Cert.scaledVertex,
      Pi.sub_apply,ray1, saturationCovector02465Cycle, fifthPentagonQuartet,Matrix.cons_val,hl,ha,hb,hh,hc,hj,hk,hs,ht,r,l,E,d,K,p,D,S,W,cut,tangent,NF29.P0_sp,NF29.P2_sp,NF29.D035_sp,NF29.D234,NF29.S_sp,a0,b0,h0,a2,b2,h2,s,t] at hlo hhi hnonneg hlimit h03 h01 h51 hq0 hq1 hq2 hcoup
  ring_nf at hlo hhi hnonneg hlimit h03 h01 h51 hq0 hq1 hq2 hcoup
  fin_cases j <;> cases flip
  on_goal 1 => refine ⟨1,0,fun c hc' => ?_⟩
  on_goal 2 => refine ⟨0,0,fun c hc' => ?_⟩
  on_goal 3 => refine ⟨1,0,fun c hc' => ?_⟩
  on_goal 4 => refine ⟨0,0,fun c hc' => ?_⟩
  on_goal 5 => refine ⟨1,1,fun c hc' => ?_⟩
  on_goal 6 => refine ⟨0,0,fun c hc' => ?_⟩
  on_goal 7 => refine ⟨1,1,fun c hc' => ?_⟩
  on_goal 8 => refine ⟨0,0,fun c hc' => ?_⟩
  on_goal 9 => refine ⟨0,1,fun c hc' => ?_⟩
  on_goal 10 => refine ⟨0,0,fun c hc' => ?_⟩
  all_goals
    rw [atC hc']
    norm_num [saturationRayDepth,Chamber234Cert.scaledEdge,Chamber234Cert.scaledVertex,
      Pi.sub_apply,ray1, saturationCovector02465Cycle, fifthPentagonQuartet,Matrix.cons_val,hl,ha,hb,hh,hc,hj,hk,hs,ht,r,l,E,d,K,p,D,S,W,cut,tangent,NF29.P0_sp,NF29.P2_sp,NF29.D035_sp,NF29.D234,NF29.S_sp,a0,b0,h0,a2,b2,h2,s,t]
    ring_nf
    linarith only [hlo,hhi,hnonneg,hlimit,h03,h01,h51,hq0,hq1,hq2,hcoup]

private def ray2 : Fin 3 → ℝ := ![(17590447847987 / 562949953421312),(-1),(-436374972074083 / 2251799813685248)]

private theorem facets2 (N : NF29 x) (hw : SaturationThreePieceWitness N) :
    CellAt (s0x_fac29 N.facets) {0,2,3,4,6,7,8} {1,5} (chamberCornerVector x ray2) := by
  obtain ⟨ha,hb,hh,hc,hj,hk,hs,ht⟩ := hw
  let F := s0x_fac29 N.facets
  have hf (i : Fin 9) : ⟪F.N i,chamberCornerVector x ray2⟫ =
      ray2 0*(F.f i (x 3)-F.f i (x 6))+ray2 1*(F.f i (x 4)-F.f i (x 6))+
        ray2 2*(F.f i (x 5)-F.f i (x 6)) := by
    simp only [chamberCornerVector,inner_add_right,real_inner_smul_right,← F.hN]
  have hD : 0 < N.D^2 := sq_pos_of_ne_zero N.hD
  constructor <;> intro j hj' <;> fin_cases j <;>
    (try (exfalso; exact (by decide : ¬ (_ ∈ _)) hj')) <;> rw [hf]
  all_goals
    dsimp only [F,s0x_fac29,NF29.facets,Matrix.cons_val,Fin.isValue,Fin.zero_eta,Fin.reduceFinMk,
      NF29.f012,NF29.f015,NF29.f023,NF29.f035,NF29.f124,NF29.f1456,NF29.f234,
      NF29.f346,NF29.f356,Face16.ofPoly]
    nf29_simp N
    norm_num [ray2,Matrix.cons_val,ha,hb,hh,hc,hj,hk,hs,ht,det3c,NF29.D]
    dsimp only [NF29.D] at hD
    nlinarith only [hD]

private theorem band2 (N : NF29 x) (hw : SaturationThreePieceWitness N) (e C : ℝ)
    (hm : enclosure (E/2) E e C) (hcoup : cut e ≤ C) :
    SaturationRayBand N saturationCovector01465Cycle {0,2,3,4,6,7,8} {1,5} e (W e) C C := by
  obtain ⟨hr,hl⟩ := slopes N hw
  obtain ⟨ha,hb,hh,hc,hj,hk,hs,ht⟩ := hw
  refine ⟨ray2,facets2 N ⟨ha,hb,hh,hc,hj,hk,hs,ht⟩,?_⟩
  intro j flip
  have atC {c : ℝ} (h : c ∈ ({C,C} : Set ℝ)) : c = C := by simpa using h
  -- Normalise the enclosure once, not in each of the ten goals.
  obtain ⟨hlo,hhi,hnonneg,hlimit,h03,h01,h51,hq0,hq1,hq2⟩ := hm
  norm_num [saturationRayDepth,Chamber234Cert.scaledEdge,Chamber234Cert.scaledVertex,
      Pi.sub_apply,ray2, saturationCovector01465Cycle, fifthPentagonQuartet,Matrix.cons_val,hl,ha,hb,hh,hc,hj,hk,hs,ht,r,l,E,d,K,p,D,S,W,cut,tangent,NF29.P0_sp,NF29.P2_sp,NF29.D035_sp,NF29.D234,NF29.S_sp,a0,b0,h0,a2,b2,h2,s,t] at hlo hhi hnonneg hlimit h03 h01 h51 hq0 hq1 hq2 hcoup
  ring_nf at hlo hhi hnonneg hlimit h03 h01 h51 hq0 hq1 hq2 hcoup
  fin_cases j <;> cases flip
  on_goal 1 => refine ⟨0,1,fun c hc' => ?_⟩
  on_goal 2 => refine ⟨0,0,fun c hc' => ?_⟩
  on_goal 3 => refine ⟨0,1,fun c hc' => ?_⟩
  on_goal 4 => refine ⟨0,0,fun c hc' => ?_⟩
  on_goal 5 => refine ⟨0,1,fun c hc' => ?_⟩
  on_goal 6 => refine ⟨0,0,fun c hc' => ?_⟩
  on_goal 7 => refine ⟨0,1,fun c hc' => ?_⟩
  on_goal 8 => refine ⟨0,1,fun c hc' => ?_⟩
  on_goal 9 => refine ⟨0,0,fun c hc' => ?_⟩
  on_goal 10 => refine ⟨0,1,fun c hc' => ?_⟩
  all_goals
    rw [atC hc']
    norm_num [saturationRayDepth,Chamber234Cert.scaledEdge,Chamber234Cert.scaledVertex,
      Pi.sub_apply,ray2, saturationCovector01465Cycle, fifthPentagonQuartet,Matrix.cons_val,hl,ha,hb,hh,hc,hj,hk,hs,ht,r,l,E,d,K,p,D,S,W,cut,tangent,NF29.P0_sp,NF29.P2_sp,NF29.D035_sp,NF29.D234,NF29.S_sp,a0,b0,h0,a2,b2,h2,s,t]
    ring_nf
    linarith only [hlo,hhi,hnonneg,hlimit,h03,h01,h51,hq0,hq1,hq2,hcoup]


/-- All metrics in the saturation enclosure of the exact 035 witness
are covered by three fixed rays. The first cut is at half the
coupling interval and the second is the section line. -/
theorem SaturationThreePieceWitness.rayMenu (N : NF29 x)
    (hw : SaturationThreePieceWitness N) (hm : SaturationCovectorMetricDomain N) :
    ChamberSaturationRayPoint N := by
  unfold ChamberSaturationRayPoint
  intro e C d'
  obtain ⟨hr,hl⟩ := slopes N hw
  have ⟨ha,hb,hh,hc,hj,hk,hs,ht⟩ := hw
  dsimp only [SaturationCovectorMetricDomain] at hm
  rw [hr,hl,ha,hb,hh,hs,ht] at hm
  have hdd : d' = d := by dsimp only [d',d,K,p]; rw [ha,hb,hh,hs,ht]; rfl
  rw [hr,hdd]
  change SaturationRayMenu N e (W e) C C
  have ⟨he,hq,_,hcap,_,h03,hupper⟩ := hm
  change 0 ≤ e at he
  change (W e)^2+l*e^2 < C at hq
  change r*e < d at hcap
  change (S*(h0-1)*e-D*W e)/p ≤ C at h03
  change C ≤ min ((-S*h0*e+(D-s)*W e)/(t-p)) (-s*W e/(1-s)) at hupper
  have hE : e ≤ E := by
    apply (le_div_iff₀ ?_).2
    · simpa only [mul_comm] using hcap.le
    · norm_num [r,D,a0,b0,h0,s,t,NF29.D035_sp]
  have hlpos : 0 ≤ l := by norm_num [l,K,r,p,D,a0,b0,h0,s,t,NF29.P0_sp,NF29.D035_sp]
  have hrpos : 0 < r := by norm_num [r,D,a0,b0,h0,s,t,NF29.D035_sp]
  have hC : 0 ≤ C :=
    (add_nonneg (sq_nonneg _) (mul_nonneg hlpos (sq_nonneg e))).trans hq.le
  have hlimit : C ≤ s*d/(1-s) := by
    have hspos : 0 < s := by norm_num [s]
    have hone : 0 < 1-s := by norm_num [s]
    refine (hupper.trans (min_le_right _ _)).trans ?_
    apply div_le_div_of_nonneg_right _ hone.le
    dsimp only [W]
    nlinarith only [mul_nonneg (mul_pos hspos hrpos).le he]
  have hpiece (lo hi : ℝ) (ha : lo ≤ e) (hb : e ≤ hi) : enclosure lo hi e C :=
    ⟨ha,hb,hC,hlimit,h03,hupper.trans (min_le_left _ _),hupper.trans (min_le_right _ _),
      tangent_le e lo C hq,tangent_le e ((lo+hi)/2) C hq,tangent_le e hi C hq⟩
  rcases le_total e (E/2) with hhalf | hhalf
  · exact Or.inl (band0 N hw e C (hpiece 0 (E/2) he hhalf))
  · rcases le_total C (cut e) with hcut | hcut
    · exact Or.inr (band1 N hw e C (hpiece (E/2) E hhalf hE) hcut)
    · exact Or.inl (band2 N hw e C (hpiece (E/2) E hhalf hE) hcut)


/-- The projected witness is excluded whenever it occurs in the
low-P0 saturation chamber. -/
theorem SaturationThreePieceWitness.rupert (N : NF29 x)
    (hw : SaturationThreePieceWitness N) (h : Chamber29Remaining N)
    (hc : ChamberFifth0153 N) (hf : Fourth0143LowerFacings N) :
    IsRupert (univ.image x) := by
  obtain ⟨hr,hl⟩ := slopes N hw
  have ⟨ha,hb,hh,_,_,_,hs,ht⟩ := hw
  have hs' : N.s < 1 := by rw [hs]; norm_num
  have hp : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t := by
    norm_num [ha,hb,hh,hs,ht,NF29.P0_sp]
  have he : (N.t*(N.h0-1)+NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t)*
        (fourth0143UpperSlope N-fourth0143LowerSlope N) = fourth0143LowerSlope N*N.b0 := by
    rw [hr,hl,ha,hb,hh,hs,ht]
    norm_num [r,l,K,p,D,a0,b0,h0,s,t,NF29.P0_sp,NF29.D035_sp]
  exact h.rupert_of_saturationRayPoint N hc hs' hp hf he
    (hw.rayMenu N (h.saturationCovector_metric_domain N hc hs' hp hf he))

end
end Minimality.H29
