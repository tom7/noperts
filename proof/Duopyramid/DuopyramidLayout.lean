module
public import Duopyramid.DuopyramidSorting

@[expose] public section
namespace TriangularDuopyramid.Wiring
open Packed Nuclear Sparse
open scoped Matrix
noncomputable section

abbrev Cell := I × I
def address (p : Cell) := (p.1.val,p.2.val)
def cells (m : I → ℕ) := (List.finRange 6).flatMap fun i => Enum.extras i.val (m i)
def base (m : I → ℕ) (i : I) : I := ⟨Enum.low (m i) % 6, Nat.mod_lt _ (by decide)⟩

structure Layout (m : I → ℕ) (s : ℕ) (a b c : Cell) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  extra : ∀ p, (p = a ∨ p = b ∨ p = c) → p.2 ≠ base m p.1
  bits : ∀ i j, bit (m i) j = 1 ↔ j = base m i ∨ (i,j) = a ∨ (i,j) = b ∨ (i,j) = c
  start : ∀ i : I, digit s i = (base m i).val
  digits : digit s 6 = a.1.val ∧ digit s 7 = b.1.val ∧ digit s 8 = c.1.val ∧
    digit s 9 = a.2.val ∧ digit s 10 = b.2.val ∧ digit s 11 = c.2.val

theorem pop_le {m} (h : Bad m) (i : I) : Enum.pop (m i) ≤ 4 := by
  have cnt := h.count
  rw [Fin.sum_univ_six] at cnt
  have p (j) := (h.masks j).info.1
  have := p 0
  have := p 1
  have := p 2
  have := p 3
  have := p 4
  have := p 5
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk] <;> omega

set_option maxHeartbeats 2000000 in
theorem row_info {m} (h : Bad m) (i : I) :
    Enum.low (m i) < 6 ∧ (Enum.extras i (m i)).length + 1 = Enum.pop (m i) ∧
    (Enum.extras i (m i)).Nodup ∧
    (∀ p ∈ Enum.extras i (m i), p.1 = i.val ∧ p.2 < 6 ∧ p.2 ≠ Enum.low (m i)) ∧
    ∀ j, bit (m i) j = 1 ↔ j.val = Enum.low (m i) ∨ (i.val,j.val) ∈ Enum.extras i (m i) := by
  have test : ∀ n : Fin 64, 0 < n.val → Enum.pop n ≤ 4 → ∀ r : I,
      Enum.low n < 6 ∧ (Enum.extras r n).length + 1 = Enum.pop n ∧
      (Enum.extras r n).Nodup ∧
      (∀ p ∈ Enum.extras r n, p.1 = r.val ∧ p.2 < 6 ∧ p.2 ≠ Enum.low n) ∧
      ∀ j, bit n j = 1 ↔ j.val = Enum.low n ∨ (r.val,j.val) ∈ Enum.extras r n := by
    decide +kernel
  exact test ⟨m i,(h.masks i).2⟩ (h.masks i).1 (pop_le h i) i

theorem three_cells {m} (h : Bad m) :
    ∃ a b c : Cell, cells m = [address a,address b,address c] := by
  have eq : cells m = Enum.extras 0 (m 0) ++ Enum.extras 1 (m 1) ++
      Enum.extras 2 (m 2) ++ Enum.extras 3 (m 3) ++ Enum.extras 4 (m 4) ++ Enum.extras 5 (m 5) := by
    rw [cells,show List.finRange 6 = [0,1,2,3,4,5] from by decide]
    simp
  have len : (cells m).length = 3 := by
    have cnt := h.count
    rw [Fin.sum_univ_six] at cnt
    rw [eq]
    simp only [List.length_append]
    have p (i) := (row_info h i).2.1
    have := p 0
    have := p 1
    have := p 2
    have := p 3
    have := p 4
    have := p 5
    norm_num at *
    omega
  have lift (p) (hp : p ∈ cells m) : ∃ x, address x = p := by
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
    have q := (row_info h i).2.2.2.1 p hi
    exact ⟨(i,⟨_,q.2.1⟩),Prod.ext q.1.symm rfl⟩
  revert len lift
  generalize cells m = l
  match l with
  | [x,y,z] =>
    intro _ lift
    obtain ⟨a,rfl⟩ := lift x (by simp)
    obtain ⟨b,rfl⟩ := lift y (by simp)
    obtain ⟨c,rfl⟩ := lift z (by simp)
    exact ⟨a,b,c,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp


theorem mem_cells {m} (h : Bad m) (p : Cell) :
    address p ∈ cells m ↔ address p ∈ Enum.extras p.1 (m p.1) := by
  constructor
  · intro hp
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
    have eq : p.1 = i := Fin.ext ((row_info h i).2.2.2.1 _ hi).1
    rw [eq]
    exact hi
  · exact fun hp => List.mem_flatMap.mpr ⟨p.1,by simp,hp⟩

theorem address_inj : Function.Injective address :=
  fun _ _ eq => Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))

set_option maxHeartbeats 2000000 in
theorem layout {t u} (h : Bad (masksOf t u)) :
    ∃ a b c, Layout (masksOf t u) (Enum.encode t u) a b c := by
  let m := masksOf t u
  obtain ⟨a,b,c,l⟩ := three_cells h
  have nd : (cells m).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => (row_info h i).2.2.1, (List.nodup_finRange 6).imp ?_⟩
    intro i j ne x hx hy
    exact ne (Fin.ext (((row_info h i).2.2.2.1 x hx).1.symm.trans
      ((row_info h j).2.2.2.1 x hy).1))
  rw [show m = masksOf t u by rfl,l] at nd
  simp [address_inj.eq_iff] at nd
  have mem (p : Cell) : address p ∈ Enum.extras p.1 (m p.1) ↔ p = a ∨ p = b ∨ p = c := by
    rw [← mem_cells h,l]
    simp [address_inj.eq_iff]
  have be (i) : (base m i).val = Enum.low (m i) := Nat.mod_eq_of_lt (row_info h i).1
  refine ⟨a,b,c,nd.1.1,nd.1.2,nd.2,?_,?_,?_ ,?_⟩
  · intro p hp e
    exact ((row_info h p.1).2.2.2.1 _ ((mem p).mpr hp)).2.2 ((congrArg Fin.val e).trans (be _))
  · intro i j
    rw [(row_info h i).2.2.2.2 j,← mem (i,j),Fin.ext_iff,be]
    rfl
  all_goals
    have rest : Enum.extras 0 (Enum.one t) ++ Enum.extras 1 (Enum.two t) ++
        Enum.extras 2 (Enum.three t) ++ Enum.extras 3 (Enum.one u) ++
        Enum.extras 4 (Enum.two u) ++ Enum.extras 5 (Enum.three u) =
        [address a,address b,address c] := by
      rw [← l,cells,show List.finRange 6 = [0,1,2,3,4,5] from by decide]
      simp [masksOf]
    have bound (i) := (row_info h i).1
    have h0 : Enum.low (Enum.one t) < 6 := bound 0
    have h1 : Enum.low (Enum.two t) < 6 := bound 1
    have h2 : Enum.low (Enum.three t) < 6 := bound 2
    have h3 : Enum.low (Enum.one u) < 6 := bound 3
    have h4 : Enum.low (Enum.two u) < 6 := bound 4
    have h5 : Enum.low (Enum.three u) < 6 := bound 5
    have mod8 (x : ℕ) : x &&& 7 = x % 8 := Nat.and_two_pow_sub_one_eq_mod x 3
    unfold Enum.encode
    simp only [rest,address]
  · intro i
    rw [be]
    fin_cases i <;> norm_num [m,masksOf,digit,mod8,Nat.shiftRight_eq_div_pow] <;> omega
  · norm_num [digit,mod8,Nat.shiftRight_eq_div_pow]
    omega

end
end TriangularDuopyramid.Wiring
