module

public import Minimality.Type29ChamberFifth1235
public import Minimality.Type29Chamber234Cover

@[expose] public section

/-! The entire opposite-front 0143 view cone as backup to the fifth-edge 1235 rim. -/

set_option autoImplicit false
open Finset Filter Topology
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.LexCell
open Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

private def rim0143 : ZMod 4 → Fin 7 := ![0, 1, 4, 3]
def fifthBackupUp : Finset (Fin 9) := {1, 3, 5, 7}
def fifthBackupDown : Finset (Fin 9) := {0, 2, 4, 6}

/-- Directions with rim 0143 and segment 04 in front of segment 13. -/
def fifthBackupViews (N : NF29 x) : Set ℝ³ :=
  {v | CellAt (s0x_fac29 N.facets) fifthBackupUp fifthBackupDown v ∧
    FrontOf (x 0) (x 4) (x 1) (x 3) v}

/-- The five homogeneous determinant inequalities for the front crossing.
The sign of the volume of 0143 decides their common orientation. -/
noncomputable def fifthBackupFrontForms (x : Fin 7 → ℝ³) (v : ℝ³) : Fin 5 → ℝ :=
  let a := x 0 - x 4
  let b := x 1 - x 3
  let c := x 3 - x 4
  let D := Split.det3 a b v
  let L := Split.det3 c b v
  let M := -Split.det3 a c v
  ![D, L, D - L, M, D - M]

private theorem fifthBackupFrontForms_add (u v : ℝ³) (t : ℝ) (i : Fin 5) :
    fifthBackupFrontForms x (u + t • v) i =
      fifthBackupFrontForms x u i + t * fifthBackupFrontForms x v i := by
  fin_cases i
  all_goals
    simp [fifthBackupFrontForms, Split.det3, PiLp.add_apply, PiLp.smul_apply]
    ring

private theorem front_of_forms {v : ℝ³} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hvol : σ * Split.det3 (x 0 - x 4) (x 1 - x 3) (x 3 - x 4) < 0)
    (hs : ∀ i, 0 < σ * fifthBackupFrontForms x v i) :
    FrontOf (x 0) (x 4) (x 1) (x 3) v := by
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  have h4 := hs 4
  simp [fifthBackupFrontForms] at h0 h1 h2 h3 h4
  apply FrontDet.frontOf
  rcases hσ with rfl | rfl
  · simp only [one_mul] at h0 h1 h2 h3 h4 hvol
    exact Or.inl ⟨h0, h1.le, sub_nonneg.mp h2.le, by linarith only [h3], by linarith only [h4], hvol⟩
  · simp only [neg_mul, one_mul] at h0 h1 h2 h3 h4 hvol
    exact Or.inr ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2],
      by linarith only [h3], by linarith only [h4], by linarith only [hvol]⟩

/-- A ray satisfying the weak signed forms is in the closure of the
backup view set if the same forms admit a strictly feasible ray. -/
theorem mem_fifthBackupViews_closure_of_signs (N : NF29 x) {q a : ℝ³} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hvol : σ * Split.det3 (x 0 - x 4) (x 1 - x 3) (x 3 - x 4) < 0)
    (hq : CellLe (s0x_fac29 N.facets) fifthBackupUp fifthBackupDown q)
    (ha : CellAt (s0x_fac29 N.facets) fifthBackupUp fifthBackupDown a)
    (hqf : ∀ i, 0 ≤ σ * fifthBackupFrontForms x q i)
    (haf : ∀ i, 0 < σ * fifthBackupFrontForms x a i) :
    q ∈ closure (fifthBackupViews N) := by
  have ht : Tendsto (fun t : ℝ => q + t • a) (𝓝[>] 0) (𝓝 q) := by
    have hc : Continuous fun t : ℝ => q + t • a := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  refine ⟨⟨?_, ?_⟩, front_of_forms hσ hvol ?_⟩
  · intro i hi
    rw [inner_add_right, real_inner_smul_right]
    exact add_pos_of_nonneg_of_pos (hq.1 i hi) (mul_pos ht (ha.1 i hi))
  · intro i hi
    rw [inner_add_right, real_inner_smul_right]
    exact add_neg_of_nonpos_of_neg (hq.2 i hi) (mul_neg_of_pos_of_neg ht (ha.2 i hi))
  · intro i
    rw [fifthBackupFrontForms_add, mul_add, mul_left_comm σ t]
    exact add_pos_of_nonneg_of_pos (hqf i) (mul_pos ht (haf i))

private theorem backup_failure (N : NF29 x)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v : ℝ³} (hv : v ∈ fifthBackupViews N) :
    ⟪x 1, v⟫ ≤ ⟪x 0, v⟫ ∧ ⟪x 3, v⟫ ≤ ⟪x 0, v⟫ ∧
      ⟪x 1, v⟫ ≤ ⟪x 4, v⟫ ∧ ⟪x 3, v⟫ ≤ ⟪x 4, v⟫ := by
  obtain ⟨hc, hf⟩ := hv
  have hv : v ≠ 0 := by
    intro hz
    have hp := hc.1 1 (by decide : 1 ∈ fifthBackupUp)
    rw [hz, inner_zero_right] at hp
    exact (lt_irrefl 0) hp
  by_contra h
  apply hn
  refine lexAny_of_clauses (s0x_fac29 N.facets) (le_refl 4) (c := rim0143) (by decide)
    (U := fifthBackupUp) (Dn := fifthBackupDown) (by decide) v 0 0
    (fun i hi => Or.inl (hc.1 i hi)) (fun i hi => Or.inl (neg_pos.mpr (hc.2 i hi))) ?_
  refine clauses_four (p := fun i => x (rim0143 i))
    (lexClause_of_notM ?_) (lexClause_of_frontOf hv hf)
  intro hm
  exact h ⟨hm.1, hm.2.2.1, hm.2.1, hm.2.2.2⟩

def fifthEdgePair : Fin 3 → Fin 7 × Fin 7 := ![(2, 1), (2, 3), (5, 1)]
def fifthBackupPair : Fin 4 → Fin 7 × Fin 7 := ![(0, 1), (0, 3), (4, 1), (4, 3)]

theorem fifthBackupRows_of_not_lexAny (N : NF29 x)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v : ℝ³} (hv : v ∈ closure (fifthBackupViews N))
    (j : Fin 4) : 0 ≤ ⟪x (fifthBackupPair j).1 - x (fifthBackupPair j).2, v⟫ := by
  have hclosed : IsClosed {u : ℝ³ | 0 ≤ ⟪x (fifthBackupPair j).1 - x (fifthBackupPair j).2, u⟫} :=
    isClosed_le continuous_const (continuous_const.inner continuous_id)
  refine closure_minimal (fun u hu => ?_) hclosed hv
  obtain ⟨h01, h03, h41, h43⟩ := backup_failure N hn hu
  change 0 ≤ ⟪x (fifthBackupPair j).1 - x (fifthBackupPair j).2, u⟫
  fin_cases j
  all_goals
    simp [fifthBackupPair, inner_sub_left, sub_nonneg]
    assumption

def fifthCoupledPair {k : ℕ} : Fin 3 ⊕ (Fin k × Fin 4) → Fin 7 × Fin 7 :=
  Sum.elim fifthEdgePair (fun i => fifthBackupPair i.2)

def fifthCoupledRay {k : ℕ} (b : Fin k → Fin 3 → ℝ) :
    Fin 3 ⊕ (Fin k × Fin 4) → Fin 3 → ℝ :=
  Sum.elim (fun _ => ![0, 0, 1]) (fun i => b i.1)

open Chamber234Cert in
/-- A finite family of backup rays, including boundary rays of the view cone,
with a conic certificate against joint weak failure. -/
def ChamberFifthBackupCover (N : NF29 x) : Prop :=
  ∃ (k : ℕ) (b : Fin k → Fin 3 → ℝ) (w : Fin 3 ⊕ (Fin k × Fin 4) → ℝ),
    (∀ i, chamberCornerVector x (b i) ∈ closure (fifthBackupViews N)) ∧
    (∀ i, 0 ≤ w i) ∧
    StrictGramSigns (∑ i, w i • chamberGramRow
      (scaledEdge N (fifthCoupledPair i).1 (fifthCoupledPair i).2) (fifthCoupledRay b i))

open Chamber234Cert in
theorem lexAny_of_chamberFifthBackupCover (N : NF29 x) (hOB : OB6 x)
    (ha : N.a2 < 0) (hc : ChamberFifth1235 N)
    (hp : N.s * (1 - N.h2) ≤ P2_sp N.a2 N.b2 N.h2 N.s N.t)
    (hb : ChamberFifthBackupCover N) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  obtain ⟨k, b, w, hview, hw, hs⟩ := hb
  obtain ⟨h21, h23, h51⟩ := fifth1235_failure N hc (fifth1235_front N ha hp) hn
  refine gramRows_false N hOB (fun i => (fifthCoupledPair i).1) (fun i => (fifthCoupledPair i).2)
    (fifthCoupledRay b) w hw hs ?_
  intro i
  rcases i with i | ⟨i, j⟩
  · change 0 ≤ ⟪x (fifthEdgePair i).1 - x (fifthEdgePair i).2, chamberCornerVector x ![0, 0, 1]⟫
    have he : chamberCornerVector x ![0, 0, 1] = x 5 - x 6 := by simp [chamberCornerVector]
    rw [he]
    fin_cases i
    all_goals
      simp [fifthEdgePair, inner_sub_left, sub_nonneg]
      assumption
  · exact fifthBackupRows_of_not_lexAny N hn (hview i) j

end Minimality.H29

end
