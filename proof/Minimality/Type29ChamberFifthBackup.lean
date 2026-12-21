module

public import Minimality.Type29ChamberFifth1235
public import Minimality.Type29Chamber234Cover

@[expose] public section

/-! Quadrilateral view cones as backups to the fifth-edge 1235 rim. -/

set_option autoImplicit false
open Finset Filter Topology
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.LexCell
open Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

inductive FifthBackupRim
  | rim0143
  | rim0142
  | rim0123
  | rim0153
  | rim0215
  | rim0235
  | rim0243
  | rim0365
  | rim1234
  | rim1235
  | rim1435
  | rim2364
  | rim3465

def FifthBackupRim.cycle : FifthBackupRim → ZMod 4 → Fin 7
  | .rim0143 => ![0, 1, 4, 3]
  | .rim0142 => ![1, 0, 2, 4]
  | .rim0123 => ![0, 1, 2, 3]
  | .rim0153 => ![0, 1, 5, 3]
  | .rim0215 => ![0, 2, 1, 5]
  | .rim0235 => ![0, 2, 3, 5]
  | .rim0243 => ![2, 4, 3, 0]
  | .rim0365 => ![0, 3, 6, 5]
  | .rim1234 => ![2, 3, 4, 1]
  | .rim1235 => ![2, 3, 5, 1]
  | .rim1435 => ![1, 4, 3, 5]
  | .rim2364 => ![3, 6, 4, 2]
  | .rim3465 => ![4, 6, 5, 3]

def FifthBackupRim.up : FifthBackupRim → Finset (Fin 9)
  | .rim0143 => {1, 3, 5, 7}
  | .rim0142 => {0, 4}
  | .rim0123 => {0, 2}
  | .rim0153 => {1, 3}
  | .rim0215 => {0, 1}
  | .rim0235 => {2, 3}
  | .rim0243 => {2, 6}
  | .rim0365 => {0, 1, 2, 4, 5, 6, 7}
  | .rim1234 => {4, 6}
  | .rim1235 => {0, 1, 2, 3}
  | .rim1435 => {0, 1, 2, 3, 4, 6}
  | .rim2364 => {6, 7}
  | .rim3465 => {0, 1, 2, 3, 4, 5, 6}

def FifthBackupRim.down : FifthBackupRim → Finset (Fin 9)
  | .rim0143 => {0, 2, 4, 6}
  | .rim0142 => {1, 2, 3, 5, 6, 7, 8}
  | .rim0123 => {1, 3, 4, 5, 6, 7, 8}
  | .rim0153 => {0, 2, 4, 5, 6, 7, 8}
  | .rim0215 => {2, 3, 4, 5, 6, 7, 8}
  | .rim0235 => {0, 1, 4, 5, 6, 7, 8}
  | .rim0243 => {0, 1, 3, 4, 5, 7, 8}
  | .rim0365 => {3, 8}
  | .rim1234 => {0, 1, 2, 3, 5, 7, 8}
  | .rim1235 => {4, 5, 6, 7, 8}
  | .rim1435 => {5, 7, 8}
  | .rim2364 => {0, 1, 2, 3, 4, 5, 8}
  | .rim3465 => {7, 8}

/-- The zero and second vertices form the front diagonal in each backup cone. -/
def fifthBackupViews (N : NF29 x) (r : FifthBackupRim) : Set ℝ³ :=
  {v | CellAt (s0x_fac29 N.facets) r.up r.down v ∧
    FrontOf (x (r.cycle 0)) (x (r.cycle 2)) (x (r.cycle 1)) (x (r.cycle 3)) v}

/-- The five homogeneous determinant inequalities for the front crossing.
The oriented volume of the four vertices decides their common sign. -/
noncomputable def quadFrontForms (p q r s v : ℝ³) : Fin 5 → ℝ :=
  let a := p - q
  let b := r - s
  let c := s - q
  let D := Split.det3 a b v
  let L := Split.det3 c b v
  let M := -Split.det3 a c v
  ![D, L, D - L, M, D - M]

theorem quadFrontForms_add (p q r s u v : ℝ³) (t : ℝ) (i : Fin 5) :
    quadFrontForms p q r s (u + t • v) i =
      quadFrontForms p q r s u i + t * quadFrontForms p q r s v i := by
  fin_cases i
  all_goals
    simp [quadFrontForms, Split.det3, PiLp.add_apply, PiLp.smul_apply]
    ring

theorem front_of_quadForms {p q r s v : ℝ³} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hvol : σ * Split.det3 (p - q) (r - s) (s - q) < 0)
    (hs : ∀ i, 0 < σ * quadFrontForms p q r s v i) :
    FrontOf p q r s v := by
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  have h4 := hs 4
  simp [quadFrontForms] at h0 h1 h2 h3 h4
  apply FrontDet.frontOf
  rcases hσ with rfl | rfl
  · simp only [one_mul] at h0 h1 h2 h3 h4 hvol
    exact Or.inl ⟨h0, h1.le, sub_nonneg.mp h2.le, by linarith only [h3], by linarith only [h4], hvol⟩
  · simp only [neg_mul, one_mul] at h0 h1 h2 h3 h4 hvol
    exact Or.inr ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2],
      by linarith only [h3], by linarith only [h4], by linarith only [hvol]⟩

noncomputable def fifthBackupFrontForms (x : Fin 7 → ℝ³) (r : FifthBackupRim) (v : ℝ³) :
    Fin 5 → ℝ :=
  quadFrontForms (x (r.cycle 0)) (x (r.cycle 2)) (x (r.cycle 1)) (x (r.cycle 3)) v

/-- A ray satisfying the weak signed forms is in the closure of the
backup view set if the same forms admit a strictly feasible ray. -/
theorem mem_fifthBackupViews_closure_of_signs (N : NF29 x) {r : FifthBackupRim} {q a : ℝ³} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hvol : σ * Split.det3 (x (r.cycle 0) - x (r.cycle 2)) (x (r.cycle 1) - x (r.cycle 3)) (x (r.cycle 3) - x (r.cycle 2)) < 0)
    (hq : CellLe (s0x_fac29 N.facets) r.up r.down q)
    (ha : CellAt (s0x_fac29 N.facets) r.up r.down a)
    (hqf : ∀ i, 0 ≤ σ * fifthBackupFrontForms x r q i)
    (haf : ∀ i, 0 < σ * fifthBackupFrontForms x r a i) :
    q ∈ closure (fifthBackupViews N r) := by
  have ht : Tendsto (fun t : ℝ => q + t • a) (𝓝[>] 0) (𝓝 q) := by
    have hc : Continuous fun t : ℝ => q + t • a := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  refine ⟨⟨?_, ?_⟩, front_of_quadForms hσ hvol ?_⟩
  · intro i hi
    rw [inner_add_right, real_inner_smul_right]
    exact add_pos_of_nonneg_of_pos (hq.1 i hi) (mul_pos ht (ha.1 i hi))
  · intro i hi
    rw [inner_add_right, real_inner_smul_right]
    exact add_neg_of_nonpos_of_neg (hq.2 i hi) (mul_neg_of_pos_of_neg ht (ha.2 i hi))
  · intro i
    rw [quadFrontForms_add, mul_add, mul_left_comm σ t]
    exact add_pos_of_nonneg_of_pos (hqf i) (mul_pos ht (haf i))

private theorem backup_failure (N : NF29 x) (r : FifthBackupRim)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v : ℝ³} (hv : v ∈ fifthBackupViews N r) :
    ⟪x (r.cycle 1), v⟫ ≤ ⟪x (r.cycle 0), v⟫ ∧
      ⟪x (r.cycle 1), v⟫ ≤ ⟪x (r.cycle 2), v⟫ ∧
      ⟪x (r.cycle 3), v⟫ ≤ ⟪x (r.cycle 0), v⟫ ∧
      ⟪x (r.cycle 3), v⟫ ≤ ⟪x (r.cycle 2), v⟫ := by
  obtain ⟨hc, hf⟩ := hv
  have hv : v ≠ 0 := by
    intro hz
    subst v
    have hu : r.up.Nonempty := by cases r <;> decide
    obtain ⟨i, hi⟩ := hu
    simpa using hc.1 i hi
  by_contra hm
  apply hn
  refine lexAny_of_clauses (s0x_fac29 N.facets) (le_refl 4) (c := r.cycle)
    (by cases r <;> decide) (U := r.up) (Dn := r.down) (by cases r <;> decide) v 0 0
    (fun i hi => Or.inl (hc.1 i hi)) (fun i hi => Or.inl (neg_pos.mpr (hc.2 i hi))) ?_
  exact clauses_four (p := fun i => x (r.cycle i))
    (lexClause_of_notM hm) (lexClause_of_frontOf hv hf)

def fifthEdgePair : Fin 3 → Fin 7 × Fin 7 := ![(2, 1), (2, 3), (5, 1)]

open Chamber234Cert in
/-- The three fifth-edge failure rows, with their nonzero columns displayed. -/
theorem fifthEdge_row_sum (N : NF29 x) (w : Fin 3 → ℝ) :
    let p := P2_sp N.a2 N.b2 N.h2 N.s N.t
    let S := S_sp N.s N.t
    (∑ i, w i • chamberGramRow
      (scaledEdge N (fifthEdgePair i).1 (fifthEdgePair i).2) ![0, 0, 1]) =
      ![0, 0, w 0 * (N.D234 - N.t) + w 1 * N.D234 + w 2 * (N.s - 1), 0,
        w 0 * (S * N.h2) + w 1 * (S * (N.h2 - 1)),
        w 0 * (p - N.s) + w 1 * p - w 2 * N.s] := by
  ext j
  fin_cases j <;>
    simp [Fin.sum_univ_three, scaledEdge, scaledVertex, fifthEdgePair, chamberGramRow, S_sp] <;>
    ring_nf <;> simp

open Chamber234Cert in
/-- The negative 55 axis obtained from the three fifth-edge depth rows. -/
def FifthEdgeTarget55 (N : NF29 x) : Prop :=
    ∃ (w : Fin 3 → ℝ) (a : ℝ) (slack : Fin 6 → ℝ),
      (∀ i, 0 ≤ w i) ∧ 0 < a ∧ GramSlackSigns slack ∧
      (∑ i, w i • chamberGramRow
        (scaledEdge N (fifthEdgePair i).1 (fifthEdgePair i).2) ![0, 0, 1]) + slack =
        ![0, 0, -a, 0, 0, 0]

open Chamber234Cert in
/-- On the full fifth-edge comparison region the three failure rows
certify the 55 target specifically. -/
theorem fifthEdge_target55 (N : NF29 x)
    (hp : N.s * (1 - N.h2) ≤ P2_sp N.a2 N.b2 N.h2 N.s N.t)
    (hc : ChamberFifth1235Comparison N) :
    FifthEdgeTarget55 N := by
  let p := P2_sp N.a2 N.b2 N.h2 N.s N.t
  let S := S_sp N.s N.t
  have hS : 0 < S := sub_pos.mpr N.hst
  have close (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i)
      (hD : w 0 * (N.D234 - N.t) + w 1 * N.D234 + w 2 * (N.s - 1) < 0)
      (h35 : 0 ≤ w 0 * (S * N.h2) + w 1 * (S * (N.h2 - 1)))
      (h45 : 0 ≤ w 0 * (p - N.s) + w 1 * p - w 2 * N.s) :
      FifthEdgeTarget55 N := by
    refine ⟨w, _, ![0, 0, 0, 0, -(w 0 * (S * N.h2) + w 1 * (S * (N.h2 - 1))),
      -(w 0 * (p - N.s) + w 1 * p - w 2 * N.s)], hw, neg_pos.mpr hD, ?_, ?_⟩
    · refine ⟨?_, le_rfl, neg_nonpos.mpr h35, neg_nonpos.mpr h45⟩
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> exact le_rfl
    · rw [fifthEdge_row_sum]
      ext j
      fin_cases j <;> simp [Pi.add_apply, p, S]
  rcases hc with ⟨hs, hD | hH⟩ | ⟨hs, hχ⟩
  · apply close ![1, 0, 0]
    · intro i
      fin_cases i <;> simp
    · simpa using sub_neg.mpr hD
    · simpa using mul_nonneg hS.le N.hh2.le
    · simpa using sub_nonneg.mpr hs
  · apply close ![N.s, 0, p - N.s]
    · intro i
      fin_cases i
      · exact N.hs.le
      · exact le_rfl
      · exact sub_nonneg.mpr hs
    · change N.s * (N.D234 - N.t) + 0 * N.D234 + (p - N.s) * (N.s - 1) < 0
      simp only [zero_mul, add_zero]
      have he : N.s * (N.D234 - N.t) + (p - N.s) * (N.s - 1) =
          -S * (N.a2 + N.s * N.h2) := by
        dsimp [p, S, P2_sp, D234, S_sp]
        ring
      rw [he]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hS) hH
    · simpa using mul_nonneg N.hs.le (mul_nonneg hS.le N.hh2.le)
    · change 0 ≤ N.s * (p - N.s) + 0 * p - (p - N.s) * N.s
      nlinarith only []
  · have hp0 : 0 ≤ p := (fifth1235_p_pos N).le
    apply close ![p, N.s - p, 0]
    · intro i
      fin_cases i
      · exact hp0
      · exact sub_nonneg.mpr hs
      · exact le_rfl
    · change p * (N.D234 - N.t) + (N.s - p) * N.D234 + 0 * (N.s - 1) < 0
      simp only [zero_mul, add_zero]
      have he : p * (N.D234 - N.t) + (N.s-p) * N.D234 =
          -S * (N.a2 * N.t - N.b2 * N.s) := by
        dsimp [p, S, P2_sp, D234, S_sp]
        ring
      rw [he]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hS) hχ
    · simp
      have he : p * (S * N.h2) + (N.s - p) * (S * (N.h2 - 1)) =
          S * (p - N.s * (1 - N.h2)) := by ring
      rw [he]
      exact mul_nonneg hS.le (sub_nonneg.mpr hp)
    · change 0 ≤ p * (p - N.s) + (N.s - p) * p - 0 * N.s
      nlinarith only []

/-- The comparison is exhaustive for certificates from these three
rows, with a feasible weak Gram assignment on its complement. -/
theorem fifthEdge_target55_iff (N : NF29 x)
    (hp : N.s * (1 - N.h2) ≤ P2_sp N.a2 N.b2 N.h2 N.s N.t) :
    FifthEdgeTarget55 N ↔ ChamberFifth1235Comparison N := by
  refine ⟨?_, fifthEdge_target55 N hp⟩
  intro h
  by_contra hc
  obtain ⟨u, hu, hu1, hu2, hu3⟩ := fifth1235_leading_failure_of_not_comparison N hc
  obtain ⟨w, a, slack, hw, ha, hs, he⟩ := h
  rw [fifthEdge_row_sum] at he
  have h2 := congrFun he (2 : Fin 6)
  have h5 := congrFun he (5 : Fin 6)
  let p := P2_sp N.a2 N.b2 N.h2 N.s N.t
  change w 0 * (N.D234 - N.t) + w 1 * N.D234 + w 2 * (N.s - 1) + slack 2 = -a at h2
  change w 0 * (p - N.s) + w 1 * p - w 2 * N.s + slack 5 = 0 at h5
  have hs2 := hs.1 2 (by decide)
  have hs5 := hs.2.2.2
  have hl := mul_nonneg (hw 0) (sub_nonneg.mpr hu2)
  have hm := mul_nonneg (hw 1) (sub_nonneg.mpr hu3)
  have hn := mul_nonneg (hw 2) (sub_nonneg.mpr hu1)
  have hz := mul_nonpos_of_nonneg_of_nonpos hu hs5
  have hy := congrArg (fun z : ℝ => u * z) h5
  dsimp only [p] at hy
  nlinarith only [h2, ha, hs2, hl, hm, hn, hz, hy]

def fifthBackupPair (r : FifthBackupRim) : Fin 4 → Fin 7 × Fin 7 :=
  ![(r.cycle 0, r.cycle 1), (r.cycle 0, r.cycle 3),
    (r.cycle 2, r.cycle 1), (r.cycle 2, r.cycle 3)]

theorem fifthBackupRows_of_not_lexAny (N : NF29 x) (r : FifthBackupRim)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v : ℝ³} (hv : v ∈ closure (fifthBackupViews N r))
    (j : Fin 4) : 0 ≤ ⟪x (fifthBackupPair r j).1 - x (fifthBackupPair r j).2, v⟫ := by
  have hclosed : IsClosed {u : ℝ³ | 0 ≤ ⟪x (fifthBackupPair r j).1 - x (fifthBackupPair r j).2, u⟫} :=
    isClosed_le continuous_const (continuous_const.inner continuous_id)
  refine closure_minimal (fun u hu => ?_) hclosed hv
  obtain ⟨h01, h21, h03, h23⟩ := backup_failure N r hn hu
  change 0 ≤ ⟪x (fifthBackupPair r j).1 - x (fifthBackupPair r j).2, u⟫
  fin_cases j
  all_goals
    simp [fifthBackupPair, inner_sub_left, sub_nonneg]
    assumption

def fifth0153EdgePair : Fin 3 → Fin 7 × Fin 7 := ![(0, 1), (0, 3), (5, 1)]

def fifthCoupledPairWith {k : ℕ} (anchor : Fin 3 → Fin 7 × Fin 7)
    (r : Fin k → FifthBackupRim) : Fin 3 ⊕ (Fin k × Fin 4) → Fin 7 × Fin 7 :=
  Sum.elim anchor (fun i => fifthBackupPair (r i.1) i.2)

def fifthCoupledPair {k : ℕ} (r : Fin k → FifthBackupRim) :
    Fin 3 ⊕ (Fin k × Fin 4) → Fin 7 × Fin 7 :=
  fifthCoupledPairWith fifthEdgePair r

def fifthCoupledRay {k : ℕ} (b : Fin k → Fin 3 → ℝ) :
    Fin 3 ⊕ (Fin k × Fin 4) → Fin 3 → ℝ :=
  Sum.elim (fun _ => ![0, 0, 1]) (fun i => b i.1)

open Chamber234Cert in
/-- A finite family of backup rays, including boundary rays of the view cone,
with a conic certificate against joint weak failure. -/
def ChamberFifthBackupCoverWith (N : NF29 x) (anchor : Fin 3 → Fin 7 × Fin 7) : Prop :=
  ∃ (k : ℕ) (r : Fin k → FifthBackupRim) (b : Fin k → Fin 3 → ℝ) (w : Fin 3 ⊕ (Fin k × Fin 4) → ℝ),
    (∀ i, chamberCornerVector x (b i) ∈ closure (fifthBackupViews N (r i))) ∧
    (∀ i, 0 ≤ w i) ∧
    StrictGramSigns (∑ i, w i • chamberGramRow
      (scaledEdge N (fifthCoupledPairWith anchor r i).1 (fifthCoupledPairWith anchor r i).2)
      (fifthCoupledRay b i))

abbrev ChamberFifthBackupCover (N : NF29 x) := ChamberFifthBackupCoverWith N fifthEdgePair

abbrev ChamberFifth0153Cover (N : NF29 x) := ChamberFifthBackupCoverWith N fifth0153EdgePair

theorem fifthCoupledRows_of_not_lexAny (N : NF29 x)
    (ha : N.a2 < 0) (hc : ChamberFifth1235LexTilt N)
    (hp : N.s * (1 - N.h2) ≤ P2_sp N.a2 N.b2 N.h2 N.s N.t)
    {k : ℕ} {r : Fin k → FifthBackupRim} {b : Fin k → Fin 3 → ℝ}
    (hview : ∀ i, chamberCornerVector x (b i) ∈ closure (fifthBackupViews N (r i)))
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) :
    ∀ i, 0 ≤ ⟪x (fifthCoupledPair r i).1 - x (fifthCoupledPair r i).2,
      chamberCornerVector x (fifthCoupledRay b i)⟫ := by
  obtain ⟨h21, h23, h51⟩ := fifth1235_failure N hc (fifth1235_front N ha hp) hn
  intro i
  rcases i with i | ⟨i, j⟩
  · change 0 ≤ ⟪x (fifthEdgePair i).1 - x (fifthEdgePair i).2, chamberCornerVector x ![0, 0, 1]⟫
    have he : chamberCornerVector x ![0, 0, 1] = x 5 - x 6 := by simp [chamberCornerVector]
    rw [he]
    fin_cases i
    all_goals
      simp [fifthEdgePair, inner_sub_left, sub_nonneg]
      assumption
  · exact fifthBackupRows_of_not_lexAny N (r i) hn (hview i) j

open Chamber234Cert in
theorem lexAny_of_chamberFifthBackupCover (N : NF29 x) (hOB : OB6 x)
    (ha : N.a2 < 0) (hc : ChamberFifth1235LexTilt N)
    (hp : N.s * (1 - N.h2) ≤ P2_sp N.a2 N.b2 N.h2 N.s N.t)
    (hb : ChamberFifthBackupCover N) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  obtain ⟨k, r, b, w, hview, hw, hs⟩ := hb
  exact gramRows_false N hOB (fun i => (fifthCoupledPair r i).1) (fun i => (fifthCoupledPair r i).2)
    (fifthCoupledRay b) w hw hs (fifthCoupledRows_of_not_lexAny N ha hc hp hview hn)

open Chamber234Cert in
theorem lexAny_of_chamberFifth0153Cover (N : NF29 x) (hOB : OB6 x)
    (ha : N.a2 < 0) (hc : ChamberFifth0153 N)
    (hb : ChamberFifth0153Cover N) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  obtain ⟨k, r, b, w, hview, hw, hs⟩ := hb
  obtain ⟨h01, h03, h51⟩ := fifth0153_failure N ha hc hn
  let pair := fifthCoupledPairWith fifth0153EdgePair r
  refine gramRows_false N hOB (fun i => (pair i).1) (fun i => (pair i).2)
    (fifthCoupledRay b) w hw hs ?_
  rintro (i | ⟨i, j⟩)
  · have he : chamberCornerVector x ![0, 0, 1] = x 5 - x 6 := by simp [chamberCornerVector]
    fin_cases i
    all_goals
      simp [pair, fifthCoupledPairWith, fifthCoupledRay, fifth0153EdgePair, he,
        inner_sub_left, sub_nonneg]
      assumption
  · exact fifthBackupRows_of_not_lexAny N (r i) hn (hview i) j

end Minimality.H29

end
