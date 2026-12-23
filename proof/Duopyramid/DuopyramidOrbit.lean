module

public import Duopyramid.DuopyramidBatch
public import Duopyramid.DuopyramidEnumeration

/-! Reduction to a canonical pair of triples. The only moves used here
are simultaneous triangle permutations, sorting rows and exchanging
the two triples. No group enumeration or orbit counts are assumed. -/
@[expose] public section
namespace TriangularDuopyramid.Packed.Enum

def Mask (a : ℕ) := 0 < a ∧ a < 64

def Rows (n t : ℕ) : Prop :=
  ∃ a b c, Mask a ∧ Mask b ∧ Mask c ∧ a ≤ b ∧ b ≤ c ∧
    pop a + pop b + pop c = 3+n ∧ pack a b c = t

private theorem finite_check :
    (List.range 64).all (fun m => m == 0 || (decide (0 < pop m) &&
      group.all fun g => decide (0 < applyMask g m) &&
        decide (applyMask g m < 64) && (pop (applyMask g m) == pop m))) = true := by
  decide +kernel

theorem Mask.info {m : ℕ} (h : Mask m) :
    0 < pop m ∧ ∀ g ∈ group, Mask (applyMask g m) ∧ pop (applyMask g m) = pop m := by
  have e := List.all_eq_true.mp finite_check m (List.mem_range.mpr h.2)
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    List.all_eq_true] at e
  exact e.resolve_left (Nat.ne_of_gt h.1)

theorem Rows.mem {n t : ℕ} (h : Rows n t) : t ∈ triples n := by
  obtain ⟨a,b,c,ha,hb,hc,ab,bc,eq,rfl⟩ := h
  have a1 := ha.info.1
  have b1 := hb.info.1
  have c1 := hc.info.1
  refine List.mem_flatMap.mpr ⟨pop a-1,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨pop b-1,List.mem_range.mpr (by omega),?_⟩
  have member (m j : ℕ) (hm : Mask m) (e : pop m = j+1) : m ∈ masks j :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hm.2,beq_iff_eq.mpr e⟩
  refine List.mem_flatMap.mpr ⟨a,member _ _ ha (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨b,member _ _ hb (by omega),?_⟩
  simp only [ab, ↓reduceIte]
  exact List.mem_map.mpr ⟨c,List.mem_filter.mpr
    ⟨member _ _ hc (by omega),decide_eq_true bc⟩,rfl⟩

theorem Rows.act_mem {n t : ℕ} (h : Rows n t) {g : ℕ × ℕ} (hg : g ∈ group) :
    Rows n (act g t) := by
  obtain ⟨a,b,c,ha,hb,hc,ab,bc,eq,rfl⟩ := h
  have hb' := hb.2
  have hc' := hc.2
  have low (x : ℕ) : x &&& 63 = x % 64 := Nat.and_two_pow_sub_one_eq_mod x 6
  have ea : one (pack a b c) = a := by
    simp only [one,pack,Nat.shiftRight_eq_div_pow]; norm_num; omega
  have eb : two (pack a b c) = b := by
    simp only [two,pack,low,Nat.shiftRight_eq_div_pow]; norm_num; omega
  have ec : three (pack a b c) = c := by
    simp only [three,pack,low]; omega
  unfold act
  rw [ea,eb,ec]
  obtain ⟨A,ap⟩ := ha.info.2 g hg
  obtain ⟨B,bp⟩ := hb.info.2 g hg
  obtain ⟨C,cp⟩ := hc.info.2 g hg
  have sort (x y z : ℕ) (hx : Mask x) (hy : Mask y) (hz : Mask z)
      (e : pop x + pop y + pop z = 3+n) :
      Rows n (pack (min (min x y) z) (max (min x y) (min z (max x y))) (max (max x y) z)) := by
    have step (i j : ℕ) (hi : Mask i) (hj : Mask j) (ij : i ≤ j)
        (e : pop i + pop j + pop z = 3+n) :
        Rows n (pack (min i z) (max i (min z j)) (max j z)) := by
      rcases le_total z i with zi|iz
      · rw [min_eq_right zi,min_eq_left (zi.trans ij),max_eq_left zi,max_eq_left (zi.trans ij)]
        exact ⟨_,_,_,hz,hi,hj,zi,ij,by omega,rfl⟩
      rcases le_total z j with zj|jz
      · rw [min_eq_left iz,min_eq_left zj,max_eq_right iz,max_eq_left zj]
        exact ⟨_,_,_,hi,hz,hj,iz,zj,by omega,rfl⟩
      rw [min_eq_left iz,min_eq_right jz,max_eq_right ij,max_eq_right jz]
      exact ⟨_,_,_,hi,hj,hz,ij,jz,e,rfl⟩
    rcases le_total x y with xy|yx
    · rw [min_eq_left xy,max_eq_right xy]; exact step x y hx hy xy e
    · rw [min_eq_right yx,max_eq_left yx]; exact step y x hy hx yx (by omega)
  exact sort _ _ _ A B C (by omega)

inductive Reach (a b : ℕ) : ℕ → ℕ → Prop where
  | start : Reach a b a b
  | permute {t u g} : Reach a b t u → g ∈ group → Reach a b (act g t) (act g u)
  | swap {t u} : Reach a b t u → Reach a b u t

theorem canonical {a b i : ℕ} (ha : Rows i a) (hb : Rows (3-i) b) :
    ∃ t u, Reach a b t u ∧ Rows i t ∧ Rows (3-i) u ∧ least t = t ∧
      ∀ g ∈ stabilizer t, u ≤ act g u := by
  classical
  let p (t u : ℕ) := Reach a b t u ∧ Rows i t ∧ Rows (3-i) u
  have h : ∃ t, ∃ u, p t u := ⟨a,b,.start,ha,hb⟩
  let t := Nat.find h
  have ht : ∃ u, p t u := Nat.find_spec h
  let u := Nat.find ht
  obtain ⟨r,x,y⟩ := (show p t u from Nat.find_spec ht)
  have moved (g) (hg : g ∈ group) : p (act g t) (act g u) :=
    ⟨r.permute hg,x.act_mem hg,y.act_mem hg⟩
  have minT (g) (hg : g ∈ group) : t ≤ act g t := Nat.find_min' h ⟨_,moved g hg⟩
  refine ⟨t,u,r,x,y,?_,?_⟩
  · suffices aux : ∀ l : List (ℕ × ℕ), (∀ g ∈ l, t ≤ act g t) →
        l.foldl (fun z g => min z (act g t)) t = t from aux _ minT
    intro l
    induction l with
    | nil => intro; rfl
    | cons g l ih =>
      intro hh
      rw [List.foldl_cons,min_eq_left (hh g (by simp))]
      exact ih fun k hk => hh k (List.mem_cons_of_mem _ hk)
  · intro g hg
    obtain ⟨hg,fix⟩ := List.mem_filter.mp hg
    have e := moved g hg
    rw [beq_iff_eq.mp fix] at e
    exact Nat.find_min' ht e

def Resolved (t u : ℕ) : Prop := det (encode t u) = 0 ∨ Good (encode t u)

theorem reduce_small (done : Proved codes) {a b i : ℕ} (small : i < 2)
    (ha : Rows i a) (hb : Rows (3-i) b) :
    ∃ t u, Reach a b t u ∧ Resolved t u := by
  obtain ⟨t,u,reach,ht,hu,minT,minU⟩ := canonical ha hb
  refine ⟨t,u,reach,?_⟩
  by_cases h : det (encode t u) = 0
  · exact Or.inl h
  right
  apply done
  refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr small,?_⟩
  refine List.mem_flatMap.mpr ⟨t,List.mem_filter.mpr ⟨ht.mem,beq_iff_eq.mpr minT⟩,?_⟩
  refine List.mem_filterMap.mpr ⟨u,hu.mem,?_⟩
  have ok : ((stabilizer t).all fun g => decide (u ≤ act g u)) = true :=
    List.all_eq_true.mpr fun g hg => decide_eq_true (minU g hg)
  simp [ok,h]

theorem Reach.trans {a b t u v w : ℕ} (r : Reach a b t u) (s : Reach t u v w) :
    Reach a b v w := by
  induction s with
  | start => exact r
  | permute _ hg ih => exact ih.permute hg
  | swap _ ih => exact ih.swap

/-- Both triples are sorted by mask. The total number of allowed
weights is nine. The determinant-zero branch is the separate stationary
or dependent calculation, not part of the numerical cover. -/
theorem reduce (done : Proved codes) {a b i j : ℕ}
    (ha : Rows i a) (hb : Rows j b) (total : i+j = 3) :
    ∃ t u, Reach a b t u ∧ Resolved t u := by
  by_cases le : i < 2
  · exact reduce_small done le ha (by rw [show 3-i = j by omega]; exact hb)
  obtain ⟨t,u,r,h⟩ := reduce_small done (show j < 2 by omega) hb
    (by rw [show 3-j = i by omega]; exact ha)
  exact ⟨t,u,(Reach.start.swap).trans r,h⟩

end TriangularDuopyramid.Packed.Enum
