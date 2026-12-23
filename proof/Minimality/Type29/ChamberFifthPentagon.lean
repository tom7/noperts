module

public import Minimality.Type29.ChamberFifthBackup

@[expose] public section

/-! Pentagonal backup views and finite certificates against all weak depth alternatives. -/

set_option autoImplicit false
open Finset Filter Topology
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.LexCell
open Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

inductive FifthPentagon
  | rim02465
  | rim12364
  | rim12365
  | rim01435
  | rim02365
  | rim01432

def FifthPentagon.cycle : FifthPentagon → ZMod 5 → Fin 7
  | .rim02465 => ![0, 2, 4, 6, 5]
  | .rim12364 => ![1, 2, 3, 6, 4]
  | .rim12365 => ![1, 2, 3, 6, 5]
  | .rim01435 => ![0, 1, 4, 3, 5]
  | .rim02365 => ![0, 2, 3, 6, 5]
  | .rim01432 => ![0, 1, 4, 3, 2]

def FifthPentagon.up : FifthPentagon → Finset (Fin 9)
  | .rim02465 => {0, 1, 4, 5}
  | .rim12364 => {4, 6, 7}
  | .rim12365 => {4, 5, 6, 7}
  | .rim01435 => {0, 2, 3, 4, 6}
  | .rim02365 => {0, 1, 4, 5, 6, 7}
  | .rim01432 => {0, 4, 6}

def fifthPentagonQuartet : Fin 5 → Fin 4 → ZMod 5 :=
  ![![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 1, 3, 4], ![0, 2, 3, 4], ![1, 2, 3, 4]]

/-- Orient each quartet so its front diagonal occupies slots 0 and 2. -/
def FifthPentagon.oriented (r : FifthPentagon) (flip : Fin 5 → Bool) (i : Fin 5) (j : Fin 4) :
    Fin 7 :=
  r.cycle (fifthPentagonQuartet i (if flip i then (![1, 0, 3, 2] : Fin 4 → Fin 4) j else j))

def FifthPentagon.view (N : NF29 x) (r : FifthPentagon) (flip : Fin 5 → Bool) (v : ℝ³) : Prop :=
  CellAt (s0x_fac29 N.facets) r.up r.upᶜ v ∧
    ∀ i, FrontOf (x (r.oriented flip i 0)) (x (r.oriented flip i 2))
      (x (r.oriented flip i 1)) (x (r.oriented flip i 3)) v

def FifthPentagon.pair (r : FifthPentagon) (flip : Fin 5 → Bool) (i : Fin 5) :
    Fin 4 → Fin 7 × Fin 7 :=
  ![(r.oriented flip i 0, r.oriented flip i 1), (r.oriented flip i 0, r.oriented flip i 3),
    (r.oriented flip i 2, r.oriented flip i 1), (r.oriented flip i 2, r.oriented flip i 3)]

theorem fifthPentagon_failure (N : NF29 x) (r : FifthPentagon) (flip : Fin 5 → Bool)
    (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v : ℝ³} (hv : r.view N flip v) :
    ∃ i, ∀ j, 0 ≤ ⟪x (r.pair flip i j).1 - x (r.pair flip i j).2, v⟫ := by
  have hne : v ≠ 0 := by
    intro hz
    subst v
    have hu : r.up.Nonempty := by cases r <;> decide
    obtain ⟨i, hi⟩ := hu
    simpa using hv.1.1 i hi
  by_contra h
  apply hn
  refine lexAny_of_clauses (s0x_fac29 N.facets) (by decide : 4 ≤ 5) (c := r.cycle)
    (by cases r <;> decide) (U := r.up) (Dn := r.upᶜ) (by cases r <;> decide) v 0 0
    (fun i hi => Or.inl (hv.1.1 i hi)) (fun i hi => Or.inl (neg_pos.mpr (hv.1.2 i hi))) ?_
  let p := fun i => x (r.cycle i)
  have hfront (i : Fin 5) := lexClause_of_frontOf (d1 := 0) (d2 := 0) hne (hv.2 i)
  have hback (i : Fin 5) :
      LexClause (x (r.oriented flip i 1)) (x (r.oriented flip i 3))
        (x (r.oriented flip i 0)) (x (r.oriented flip i 2)) v 0 0 := by
    apply lexClause_of_notM
    intro hm
    apply h
    refine ⟨i, fun j => ?_⟩
    fin_cases j
    · simpa [FifthPentagon.pair, inner_sub_left, sub_nonneg] using hm.1
    · simpa [FifthPentagon.pair, inner_sub_left, sub_nonneg] using hm.2.2.1
    · simpa [FifthPentagon.pair, inner_sub_left, sub_nonneg] using hm.2.1
    · simpa [FifthPentagon.pair, inner_sub_left, sub_nonneg] using hm.2.2.2
  apply clauses_five (p := p)
  all_goals
    first
    | cases hf : flip 0 <;> first
      | simpa [p, FifthPentagon.oriented, fifthPentagonQuartet, hf] using hfront 0
      | simpa [p, FifthPentagon.oriented, fifthPentagonQuartet, hf] using hback 0
    | cases hf : flip 1 <;> first
      | simpa [p, FifthPentagon.oriented, fifthPentagonQuartet, hf] using hfront 1
      | simpa [p, FifthPentagon.oriented, fifthPentagonQuartet, hf] using hback 1
    | cases hf : flip 2 <;> first
      | simpa [p, FifthPentagon.oriented, fifthPentagonQuartet, hf] using hfront 2
      | simpa [p, FifthPentagon.oriented, fifthPentagonQuartet, hf] using hback 2
    | cases hf : flip 3 <;> first
      | simpa [p, FifthPentagon.oriented, fifthPentagonQuartet, hf] using hfront 3
      | simpa [p, FifthPentagon.oriented, fifthPentagonQuartet, hf] using hback 3
    | cases hf : flip 4 <;> first
      | simpa [p, FifthPentagon.oriented, fifthPentagonQuartet, hf] using hfront 4
      | simpa [p, FifthPentagon.oriented, fifthPentagonQuartet, hf] using hback 4

/-- Weak pentagon failure persists at limits, including directions on a facet wall. -/
theorem fifthPentagon_failure_of_mem_closure (N : NF29 x) (r : FifthPentagon)
    (flip : Fin 5 → Bool) (hn : ¬ LexAny29 (s0x_fac29 N.facets)) {v : ℝ³}
    (hv : v ∈ closure {u | r.view N flip u}) :
    ∃ i, ∀ j, 0 ≤ ⟪x (r.pair flip i j).1 - x (r.pair flip i j).2, v⟫ := by
  let failures (i : Fin 5) : Set ℝ³ :=
    ⋂ j : Fin 4, {u | 0 ≤ ⟪x (r.pair flip i j).1 - x (r.pair flip i j).2, u⟫}
  have hclosed : IsClosed (⋃ i, failures i) := by
    apply isClosed_iUnion_of_finite
    intro i
    apply isClosed_iInter
    intro j
    exact isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hsubset : {u | r.view N flip u} ⊆ ⋃ i, failures i := by
    intro u hu
    simpa [failures] using fifthPentagon_failure N r flip hn hu
  simpa [failures] using closure_minimal hsubset hclosed hv

abbrev PentRows (k m : ℕ) := (Fin 3 ⊕ (Fin k × Fin 4)) ⊕ (Fin m × Fin 4)

def pentPair {k m : ℕ} (r : Fin k → FifthBackupRim) (pr : Fin m → FifthPentagon)
    (flip : Fin m → Fin 5 → Bool) (choice : Fin m → Fin 5) :
    PentRows k m → Fin 7 × Fin 7 :=
  Sum.elim (fifthCoupledPair r) (fun i => (pr i.1).pair (flip i.1) (choice i.1) i.2)

def pentRay {k m : ℕ} (b : Fin k → Fin 3 → ℝ) (a : Fin m → Fin 3 → ℝ) :
    PentRows k m → Fin 3 → ℝ :=
  Sum.elim (fifthCoupledRay b) (fun i => a i.1)

def pentRowAllowed (useFifth : Bool) {k m : ℕ} : PentRows k m → Prop
  | .inl (.inl _) => useFifth = true
  | _ => True

open Chamber234Cert in
/-- A family of pentagon views covers if every simultaneous choice of a
failing quartet has a certificate against the shared quadrilateral rows. -/
def ChamberPentagonCoverWith (N : NF29 x) (useFifth : Bool) : Prop :=
  ∃ (k m : ℕ) (r : Fin k → FifthBackupRim) (b : Fin k → Fin 3 → ℝ)
    (pr : Fin m → FifthPentagon) (flip : Fin m → Fin 5 → Bool) (a : Fin m → Fin 3 → ℝ),
    (∀ i, chamberCornerVector x (b i) ∈ closure (fifthBackupViews N (r i))) ∧
    (∀ i, chamberCornerVector x (a i) ∈ closure {u | (pr i).view N (flip i) u}) ∧
    ∀ choice : Fin m → Fin 5, ∃ l ≤ 7,
      ∃ (j : Fin l → PentRows k m) (w : Fin l → ℝ), (∀ i, pentRowAllowed useFifth (j i)) ∧ (∀ i, 0 ≤ w i) ∧
        StrictGramSigns (∑ i, w i • chamberGramRow
          (scaledEdge N (pentPair r pr flip choice (j i)).1 (pentPair r pr flip choice (j i)).2)
          (pentRay b a (j i)))

abbrev ChamberFifthPentagonCover (N : NF29 x) := ChamberPentagonCoverWith N true

/-- A certificate using only the quadrilateral and pentagon views. -/
abbrev ChamberPentagonCover (N : NF29 x) := ChamberPentagonCoverWith N false

open Chamber234Cert in
private theorem lexAny_of_chamberPentagonCoverWith (N : NF29 x) (hOB : OB6 x)
    (useFifth : Bool)
    (hedge : useFifth = true → ¬ LexAny29 (s0x_fac29 N.facets) → ∀ i : Fin 3,
      0 ≤ ⟪x (fifthEdgePair i).1 - x (fifthEdgePair i).2, x 5 - x 6⟫)
    (h : ChamberPentagonCoverWith N useFifth) : LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  obtain ⟨k, m, r, b, pr, flip, a, hquad, hpent, hcert⟩ := h
  have hf (i : Fin m) := fifthPentagon_failure_of_mem_closure N (pr i) (flip i) hn (hpent i)
  choose choice hrows using hf
  obtain ⟨l, _, j, w, hj, hw, hs⟩ := hcert choice
  refine gramRows_false N hOB (fun i => (pentPair r pr flip choice (j i)).1)
    (fun i => (pentPair r pr flip choice (j i)).2) (fun i => pentRay b a (j i)) w hw hs ?_
  intro i
  rcases he : j i with (d | ⟨d, e⟩) | ⟨d, e⟩
  · have hallowed : useFifth = true := by simpa [he, pentRowAllowed] using hj i
    have hvec : chamberCornerVector x ![0, 0, 1] = x 5 - x 6 := by simp [chamberCornerVector]
    simpa [pentPair, pentRay, fifthCoupledPair, fifthCoupledPairWith, fifthCoupledRay, hvec] using
      hedge hallowed hn d
  · exact fifthBackupRows_of_not_lexAny N (r d) hn (hquad d) e
  · exact hrows d e

theorem lexAny_of_chamberPentagonCover (N : NF29 x) (hOB : OB6 x)
    (h : ChamberPentagonCover N) : LexAny29 (s0x_fac29 N.facets) :=
  lexAny_of_chamberPentagonCoverWith N hOB false (fun he => Bool.noConfusion he) h

theorem lexAny_of_chamberFifthPentagonCover (N : NF29 x) (hOB : OB6 x)
    (ha : N.a2 < 0) (hc : ChamberFifth1235LexTilt N)
    (hp : N.s * (1 - N.h2) ≤ P2_sp N.a2 N.b2 N.h2 N.s N.t)
    (h : ChamberFifthPentagonCover N) : LexAny29 (s0x_fac29 N.facets) := by
  apply lexAny_of_chamberPentagonCoverWith N hOB true _ h
  intro _ hn i
  obtain ⟨h21, h23, h51⟩ := fifth1235_failure N hc (fifth1235_front N ha hp) hn
  fin_cases i
  · simpa [fifthEdgePair, inner_sub_left, sub_nonneg] using h21
  · simpa [fifthEdgePair, inner_sub_left, sub_nonneg] using h23
  · simpa [fifthEdgePair, inner_sub_left, sub_nonneg] using h51

end Minimality.H29

end
