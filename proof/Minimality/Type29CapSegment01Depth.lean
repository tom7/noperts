module

public import Minimality.Type29CapSegment01

@[expose] public section

open scoped RealInnerProductSpace
open Minimality.H21

namespace Minimality.H29

/-- Sort the four positions of a cyclically ordered quartet, retaining
their cyclic orientation. -/
private theorem segment01_sorted_rotation :
    ∀ B b c d : Fin 6, 0 < b → b < c → c < d →
      ∃ i j k l : Fin 6, i < j ∧ j < k ∧ k < l ∧
        ((B,B+b,B+c,B+d) = (i,j,k,l) ∨ (B,B+b,B+c,B+d) = (j,k,l,i) ∨
          (B,B+b,B+c,B+d) = (k,l,i,j) ∨ (B,B+b,B+c,B+d) = (l,i,j,k)) := by
  intro B b c d hb hbc hcd
  have hB := B.isLt
  have hb6 := b.isLt
  have hc6 := c.isLt
  have hd6 := d.isLt
  by_cases h0 : B.val+d.val < 6
  · refine ⟨B,B+b,B+c,B+d,?_,?_,?_,Or.inl rfl⟩ <;>
      simp only [Fin.lt_def,Fin.val_add] at * <;> omega
  by_cases h1 : B.val+c.val < 6
  · refine ⟨B+d,B,B+b,B+c,?_,?_,?_,Or.inr (Or.inl rfl)⟩ <;>
      simp only [Fin.lt_def,Fin.val_add] at * <;> omega
  by_cases h2 : B.val+b.val < 6
  · refine ⟨B+c,B+d,B,B+b,?_,?_,?_,Or.inr (Or.inr (Or.inl rfl))⟩ <;>
      simp only [Fin.lt_def,Fin.val_add] at * <;> omega
  · refine ⟨B+b,B+c,B+d,B,?_,?_,?_,Or.inr (Or.inr (Or.inr rfl))⟩ <;>
      simp only [Fin.lt_def,Fin.val_add] at * <;> omega

private theorem segment01_alt_of_not_robUni (z : ZMod 6 → ℝ) (h : ¬ RobUni z) :
    ∃ i j k l : Fin 6, i < j ∧ j < k ∧ k < l ∧ NF29.Alt4 (z i) (z j) (z k) (z l) := by
  simp only [RobUni, not_forall, not_not] at h
  obtain ⟨B,b,c,d,hb,hbc,hcd,hd,h1,h2,h3,h4⟩ := h
  have hc : c < 6 := hcd.trans hd
  have hb' : b < 6 := hbc.trans hc
  let B0 : Fin 6 := B
  obtain ⟨i,j,k,l,hij,hjk,hkl,hr⟩ :=
    segment01_sorted_rotation B0 ⟨b,hb'⟩ ⟨c,hc⟩ ⟨d,hd⟩ hb hbc hcd
  have eb : (b : ZMod 6) = (⟨b,hb'⟩ : Fin 6) := Fin.ext (Nat.mod_eq_of_lt hb')
  have ec : (c : ZMod 6) = (⟨c,hc⟩ : Fin 6) := Fin.ext (Nat.mod_eq_of_lt hc)
  have ed : (d : ZMod 6) = (⟨d,hd⟩ : Fin 6) := Fin.ext (Nat.mod_eq_of_lt hd)
  simp only [eb,ec,ed] at h1 h2 h3 h4
  let f (i : Fin 6) := z i
  change f (B0 + ⟨b,hb'⟩) ≤ f B0 at h1
  change f (B0 + ⟨b,hb'⟩) ≤ f (B0 + ⟨c,hc⟩) at h2
  change f (B0 + ⟨d,hd⟩) ≤ f B0 at h3
  change f (B0 + ⟨d,hd⟩) ≤ f (B0 + ⟨c,hc⟩) at h4
  refine ⟨i,j,k,l,hij,hjk,hkl,?_⟩
  rcases hr with hr | hr | hr | hr
  all_goals
    have e0 := congrArg Prod.fst hr
    have e1 := congrArg (fun p => p.2.1) hr
    have e2 := congrArg (fun p => p.2.2.1) hr
    have e3 := congrArg (fun p => p.2.2.2) hr
    dsimp only at e0 e1 e2 e3
    simp only [e1,e2,e3] at h1 h2 h3 h4
    simp only [e0] at h1 h2 h3 h4
    first
    | exact Or.inl ⟨h1,h3,h2,h4⟩
    | exact Or.inr ⟨h3,h1,h4,h2⟩
    | exact Or.inl ⟨h4,h2,h3,h1⟩
    | exact Or.inr ⟨h2,h4,h1,h3⟩

private theorem segment01_shift (i j : Fin 6) (d : ℕ)
    (h : (i.val+d)%6 = j.val) : @HAdd.hAdd (ZMod 6) (ZMod 6) (ZMod 6) inferInstance i (d : ZMod 6) = j := by
  have hd : (d : ZMod 6) = (⟨d%6,Nat.mod_lt _ (by decide)⟩ : Fin 6) := rfl
  rw [hd]
  apply Fin.ext
  change (i.val+d%6)%6 = j.val
  rw [Nat.add_mod_mod, h]

private theorem segment01_not_robUni_of_alt (z : ZMod 6 → ℝ)
    {i j k l : Fin 6} (hij : i < j) (hjk : j < k) (hkl : k < l)
    (ha : NF29.Alt4 (z i) (z j) (z k) (z l)) : ¬ RobUni z := by
  intro hu
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have hl := l.isLt
  change i.val < j.val at hij
  change j.val < k.val at hjk
  change k.val < l.val at hkl
  rcases ha with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
  · have H := hu i (j.val-i.val) (k.val-i.val) (l.val-i.val)
      (by omega) (by omega) (by omega) (by omega)
    rw [segment01_shift i j (j.val-i.val) (by omega),segment01_shift i k (k.val-i.val) (by omega),
      segment01_shift i l (l.val-i.val) (by omega)] at H
    exact H ⟨h1,h3,h2,h4⟩
  · have H := hu j (k.val-j.val) (l.val-j.val) (6+i.val-j.val)
      (by omega) (by omega) (by omega) (by omega)
    rw [segment01_shift j k (k.val-j.val) (by omega),segment01_shift j l (l.val-j.val) (by omega),
      segment01_shift j i (6+i.val-j.val) (by omega)] at H
    exact H ⟨h2,h4,h1,h3⟩

/-- The five rim vertices common to both choices of tied facings. -/
def segment01Tail : Fin 5 → Fin 7 := ![2,3,4,6,5]

def Segment01TailAlt (z : Fin 7 → ℝ) : Prop :=
  ∃ i j k l : Fin 5, i < j ∧ j < k ∧ k < l ∧
    NF29.Alt4 (z (segment01Tail i)) (z (segment01Tail j))
      (z (segment01Tail k)) (z (segment01Tail l))

def Segment01PivotHigh (z : Fin 7 → ℝ) (p : Fin 7) : Prop :=
  ∃ i j k : Fin 5, i < j ∧ j < k ∧
    let a := z (segment01Tail i)
    let b := z (segment01Tail j)
    let c := z (segment01Tail k)
    a ≤ z p ∧ c ≤ z p ∧ a ≤ b ∧ c ≤ b

def Segment01PivotLow (z : Fin 7 → ℝ) (p : Fin 7) : Prop :=
  ∃ i j k : Fin 5, i < j ∧ j < k ∧
    let a := z (segment01Tail i)
    let b := z (segment01Tail j)
    let c := z (segment01Tail k)
    z p ≤ a ∧ z p ≤ c ∧ b ≤ a ∧ b ≤ c

private theorem segment01_failure (z : Fin 7 → ℝ) (tieUp : Bool)
    (h : ¬ RobUni (fun i : ZMod 6 => z (segment01Cycle tieUp i))) :
    Segment01TailAlt z ∨ Segment01PivotHigh z (if tieUp then 0 else 1) ∨
      Segment01PivotLow z (if tieUp then 0 else 1) := by
  obtain ⟨i,j,k,l,hij,hjk,hkl,ha⟩ := segment01_alt_of_not_robUni _ h
  have hj : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hij
  have hk : 0 < k.val := hj.trans hjk
  have hl : 0 < l.val := hk.trans hkl
  let J : Fin 5 := ⟨j.val-1,by omega⟩
  let K : Fin 5 := ⟨k.val-1,by omega⟩
  let L : Fin 5 := ⟨l.val-1,by omega⟩
  have hJK : J < K := by change j.val-1 < k.val-1; omega
  have hKL : K < L := by change k.val-1 < l.val-1; omega
  have he (a : Fin 6) (ha : 0 < a.val) :
      segment01Cycle tieUp a = segment01Tail ⟨a.val-1,by omega⟩ := by
    fin_cases a
    · exact ((by decide : ¬ 0 < (0 : ℕ)) ha).elim
    all_goals rfl
  rw [he j hj,he k hk,he l hl] at ha
  by_cases hi : i.val = 0
  · have hi0 : i = 0 := Fin.ext hi
    subst i
    rcases ha with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4⟩
    · exact Or.inr (Or.inl ⟨J,K,L,hJK,hKL,h1,h2,h3,h4⟩)
    · exact Or.inr (Or.inr ⟨J,K,L,hJK,hKL,h1,h3,h2,h4⟩)
  · have hi' : 0 < i.val := Nat.pos_of_ne_zero hi
    rw [he i hi'] at ha
    exact Or.inl ⟨⟨i.val-1,by omega⟩,J,K,L,by change i.val-1 < j.val-1; omega,
      hJK,hKL,ha⟩

private theorem segment01_failure_iff (z : Fin 7 → ℝ) (tieUp : Bool) :
    (¬ RobUni (fun i : ZMod 6 => z (segment01Cycle tieUp i))) ↔
      Segment01TailAlt z ∨ Segment01PivotHigh z (if tieUp then 0 else 1) ∨
        Segment01PivotLow z (if tieUp then 0 else 1) := by
  refine ⟨segment01_failure z tieUp, ?_⟩
  let f (i : Fin 6) := segment01Cycle tieUp i
  have hs (i : Fin 5) : f i.succ = segment01Tail i := by
    fin_cases i <;> rfl
  have h0 : f 0 = (if tieUp then 0 else 1) := rfl
  rintro (⟨i,j,k,l,hij,hjk,hkl,h⟩ | ⟨i,j,k,hij,hjk,h⟩ | ⟨i,j,k,hij,hjk,h⟩)
  · apply segment01_not_robUni_of_alt _ (i := i.succ) (j := j.succ) (k := k.succ) (l := l.succ)
      (Fin.succ_lt_succ_iff.mpr hij) (Fin.succ_lt_succ_iff.mpr hjk) (Fin.succ_lt_succ_iff.mpr hkl)
    change NF29.Alt4 (z (f i.succ)) (z (f j.succ)) (z (f k.succ)) (z (f l.succ))
    simpa only [hs] using h
  · apply segment01_not_robUni_of_alt _ (i := 0) (j := i.succ) (k := j.succ) (l := k.succ)
      (Fin.succ_pos i) (Fin.succ_lt_succ_iff.mpr hij) (Fin.succ_lt_succ_iff.mpr hjk)
    change NF29.Alt4 (z (f 0)) (z (f i.succ)) (z (f j.succ)) (z (f k.succ))
    simp only [h0,hs]
    exact Or.inl h
  · apply segment01_not_robUni_of_alt _ (i := 0) (j := i.succ) (k := j.succ) (l := k.succ)
      (Fin.succ_pos i) (Fin.succ_lt_succ_iff.mpr hij) (Fin.succ_lt_succ_iff.mpr hjk)
    change NF29.Alt4 (z (f 0)) (z (f i.succ)) (z (f j.succ)) (z (f k.succ))
    simp only [h0,hs]
    exact Or.inr ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩

/-- Four exhaustive alternatives for simultaneous failure at the two
segment 01 rims. The order of the two endpoint depths is the only
assumption on the seven depth values. -/
theorem segment01_joint_failure_iff (z : Fin 7 → ℝ) (h01 : z 0 ≤ z 1) :
    ((¬ RobUni (fun i : ZMod 6 => z (segment01Cycle true i))) ∧
      (¬ RobUni (fun i : ZMod 6 => z (segment01Cycle false i)))) ↔
    Segment01TailAlt z ∨ Segment01PivotHigh z 0 ∨ Segment01PivotLow z 1 ∨
      (Segment01PivotLow z 0 ∧ Segment01PivotHigh z 1) := by
  rw [segment01_failure_iff z true,segment01_failure_iff z false]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨ht | hh | hl, ht' | hh' | hl'⟩
    all_goals first
      | exact Or.inl ht
      | exact Or.inl ht'
      | exact Or.inr (Or.inl hh)
      | exact Or.inr (Or.inr (Or.inl hl'))
      | exact Or.inr (Or.inr (Or.inr ⟨hl,hh'⟩))
  · rintro (ht | hh | hl | ⟨hl,hh⟩)
    · exact ⟨Or.inl ht,Or.inl ht⟩
    · obtain ⟨i,j,k,hij,hjk,h1,h2,h3,h4⟩ := hh
      exact ⟨Or.inr (Or.inl ⟨i,j,k,hij,hjk,h1,h2,h3,h4⟩),
        Or.inr (Or.inl ⟨i,j,k,hij,hjk,h1.trans h01,h2.trans h01,h3,h4⟩)⟩
    · obtain ⟨i,j,k,hij,hjk,h1,h2,h3,h4⟩ := hl
      exact ⟨Or.inr (Or.inr ⟨i,j,k,hij,hjk,h01.trans h1,h01.trans h2,h3,h4⟩),
        Or.inr (Or.inr ⟨i,j,k,hij,hjk,h1,h2,h3,h4⟩)⟩
    · exact ⟨Or.inr (Or.inr hl),Or.inr (Or.inl hh)⟩

/-- Joint failure at 01 leaves four possibilities. A quartet can lie
entirely in the common tail, either pivot order can persist across
both rims, or the low pivot can switch to a high pivot. -/
theorem Chamber29Remaining.segment01_joint_depth {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : Chamber29Remaining N)
    (h6 : 0 < N.DG4+N.b2)
    (h7 : NF29.P0_sp N.a0 N.b0 N.h0 N.s N.t < N.t)
    (h8 : NF29.D035_sp N.a0 N.b0 N.h0 N.s N.t < N.s) :
    let z := fun i : Fin 7 => ⟪x i,x 1-x 0⟫
    Segment01TailAlt z ∨ Segment01PivotHigh z 0 ∨ Segment01PivotLow z 1 ∨
      (Segment01PivotLow z 0 ∧ Segment01PivotHigh z 1) := by
  let z := fun i : Fin 7 => ⟪x i,x 1-x 0⟫
  have h01 : z 0 ≤ z 1 := by
    have he : 0 ≤ ⟪x 1-x 0,x 1-x 0⟫ := real_inner_self_nonneg
    rw [inner_sub_left] at he
    exact sub_nonneg.mp he
  exact (segment01_joint_failure_iff z h01).mp
    ⟨h.segment01_depth_failure h6 h7 h8 true,h.segment01_depth_failure h6 h7 h8 false⟩

/-- Combining the low diagonals in views 02 and 03 forces the
segment 01 projection of vertex 3 past that of vertex 0 by at least
the squared length of edge 02. -/
theorem Chamber29Remaining.segment01_depth3_lower {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : Chamber29Remaining N) (hh0 : 1 < N.h0) (hh : N.h2 < N.h0)
    (h346 : 0 < N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0))
    (h356 : 0 < (1-N.t)*(N.a2-N.a0)+N.s*((N.b2+N.h2)-(N.b0+N.h0))) :
    ‖x 2-x 0‖^2 ≤ ⟪x 3-x 0,x 1-x 0⟫ := by
  have h02 := (h.segment02_1235_low25 hh h346 h356).2.2.1
  have h03 := (h.segment03_1235_low25 hh0).1
  have hb : ⟪x 2-x 0,x 2-x 0⟫ ≤ ⟪x 3-x 0,x 2-x 0⟫ := by
    simp only [inner_sub_left]
    linarith only [h02]
  have hc : ⟪x 2-x 0,x 3-x 0⟫ ≤ ⟪x 1-x 0,x 3-x 0⟫ := by
    simp only [inner_sub_left]
    linarith only [h03]
  rw [← real_inner_self_eq_norm_sq]
  rw [← real_inner_comm (x 3-x 0) (x 2-x 0)] at hb
  rw [← real_inner_comm (x 1-x 0) (x 3-x 0)] at hc
  exact hb.trans hc

/-- In the joint 1235-facing sector, vertex 3 lies strictly above
vertex 0 in view 01. -/
theorem Chamber29Remaining.segment01_depth0_lt_depth3 {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : Chamber29Remaining N) (hh0 : 1 < N.h0) (hh : N.h2 < N.h0)
    (h346 : 0 < N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0))
    (h356 : 0 < (1-N.t)*(N.a2-N.a0)+N.s*((N.b2+N.h2)-(N.b0+N.h0))) :
    ⟪x 0,x 1-x 0⟫ < ⟪x 3,x 1-x 0⟫ := by
  have he := h.segment01_depth3_lower hh0 hh h346 h356
  have hn : 0 < ‖x 2-x 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (N.inj.ne (by decide)))
  have hp := (pow_pos hn 2).trans_le he
  rw [inner_sub_left] at hp
  exact sub_pos.mp hp

/-- The other low-depth comparison in the 02 sector makes
triangle 012 nonacute at vertex 2 as well. -/
theorem Chamber29Remaining.segment02_1235_length01_bound {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : Chamber29Remaining N) (hh : N.h2 < N.h0)
    (h346 : 0 < N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0))
    (h356 : 0 < (1-N.t)*(N.a2-N.a0)+N.s*((N.b2+N.h2)-(N.b0+N.h0))) :
    ‖x 2-x 0‖^2 + ‖x 1-x 2‖^2 ≤ ‖x 1-x 0‖^2 := by
  have hd := (h.segment02_1235_low25 hh h346 h356).1
  have hp : 0 ≤ ⟪x 2-x 0,x 1-x 2⟫ := by
    rw [real_inner_comm (x 1-x 2) (x 2-x 0),inner_sub_left]
    exact sub_nonneg.mpr hd
  rw [show x 1-x 0 = (x 2-x 0)+(x 1-x 2) by abel,norm_add_sq_real]
  linarith only [hp]

/-- The mixed depth order gives a shape-dependent contraction of
edge 02 relative to 01 when both 1235 obstructions apply. -/
theorem Chamber29Remaining.segment01_mixed_length_bound {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : Chamber29Remaining N) (hh0 : 1 < N.h0) (hh : N.h2 < N.h0)
    (h346 : 0 < N.t*((N.a2+N.h2)-(N.a0+N.h0))+(1-N.s)*(N.b2-N.b0))
    (h356 : 0 < (1-N.t)*(N.a2-N.a0)+N.s*((N.b2+N.h2)-(N.b0+N.h0)))
    (h32 : ⟪x 3,x 1-x 0⟫ ≤ ⟪x 2,x 1-x 0⟫)
    (h35 : ⟪x 3,x 1-x 0⟫ ≤ ⟪x 5,x 1-x 0⟫) :
    (-N.a2+N.DG5)*‖x 2-x 0‖^2 ≤ N.DG5*‖x 1-x 0‖^2 := by
  let w := x 1-x 0
  let z := fun i : Fin 7 => ⟪x i,w⟫
  let A := -N.a2
  let B := -N.a0
  let C := A*N.b0-B*N.b2
  let D := A*N.h0-B*N.h2
  let E := A-B-C-D
  have heq : A*z 0 = B*z 2+C*z 5+D*z 3+E*z 1 := capSegment1235_balance N w
  have hE : E = -N.DG5 := by dsimp only [E,A,B,C,D,NF29.DG5,NF29.D02,NF29.dG]; ring
  have hsum : A = B+C+D+E := by dsimp only [E]; ring
  have hB : 0 < B := neg_pos.mpr N.ha0
  have hC : 0 < C := sub_pos.mpr
    ((mul_neg_of_pos_of_neg hB N.hb2).trans (mul_pos (neg_pos.mpr h.1.1) h.1.2.1))
  have hp2 := mul_nonneg hB.le (sub_nonneg.mpr h32)
  have hp5 := mul_nonneg hC.le (sub_nonneg.mpr h35)
  have he0 := congrArg (fun t : ℝ => t*z 0) hE
  have he1 := congrArg (fun t : ℝ => t*z 1) hE
  have he3 := congrArg (fun t : ℝ => t*z 3) hE
  have hs3 := congrArg (fun t : ℝ => t*z 3) hsum
  have hineq : (A+N.DG5)*(z 3-z 0) ≤ N.DG5*(z 1-z 0) := by
    change 0 ≤ B*(z 2-z 3) at hp2
    change 0 ≤ C*(z 5-z 3) at hp5
    nlinarith only [heq,hp2,hp5,he0,he1,he3,hs3]
  have hin : ‖x 2-x 0‖^2 ≤ z 3-z 0 := by
    rw [← inner_sub_left]
    exact h.segment01_depth3_lower hh0 hh h346 h356
  have hhigh : z 1-z 0 = ‖x 1-x 0‖^2 := by
    dsimp only [z,w]
    rw [← inner_sub_left,real_inner_self_eq_norm_sq]
  rw [hhigh] at hineq
  have hpos : 0 < N.DG5 := N.hDG5
  exact (mul_le_mul_of_nonneg_left hin (add_nonneg (neg_nonneg.mpr h.1.1.le) hpos.le)).trans hineq

end Minimality.H29
