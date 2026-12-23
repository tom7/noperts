module
public import Duopyramid.DuopyramidReindex

@[expose] public section
namespace TriangularDuopyramid.Wiring
open Packed Nuclear Sparse
open scoped Matrix
noncomputable section

open Packed.Enum
def exchange : I ≃ I :=
  Equiv.mk ![3,4,5,0,1,2] ![3,4,5,0,1,2] (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;> rfl)

theorem exchange_flip : Flip exchange := by intro i; fin_cases i <;> decide

variable {a b c d e f : ℕ}
theorem Bad.swap (h : Bad ![a,b,c,d,e,f]) : Bad ![d,e,f,a,b,c] := by
  convert h.rows (.inr exchange_flip) using 1
  funext i
  fin_cases i <;> rfl

theorem Bad.cmp (h : Bad ![a,b,c,d,e,f]) : Bad ![min a b,max a b,c,d,e,f] := by
  rcases le_total a b with l|l
  · rwa [min_eq_left l,max_eq_right l]
  rw [min_eq_right l,max_eq_left l]
  have p : Block (Equiv.swap (0 : I) 1) := by intro i; fin_cases i <;> decide
  convert h.rows (.inl p) using 1
  funext i
  fin_cases i <;> rfl

theorem Bad.cmp' (h : Bad ![a,b,c,d,e,f]) : Bad ![a,min c b,max b c,d,e,f] := by
  rcases le_total b c with l|l
  · rwa [min_eq_right l,max_eq_right l]
  rw [min_eq_left l,max_eq_left l]
  have p : Block (Equiv.swap (1 : I) 2) := by intro i; fin_cases i <;> decide
  convert h.rows (.inl p) using 1
  funext i
  fin_cases i <;> rfl

def small (a b c : ℕ) := min (min a b) c
def mid (a b c : ℕ) := max (min a b) (min c (max a b))
def big (a b c : ℕ) := max (max a b) c

theorem Bad.sort (h : Bad ![a,b,c,d,e,f]) :
    Bad ![small a b c,mid a b c,big a b c,d,e,f] := by
  have eq : min (min a b) (min c (max a b)) = small a b c := by unfold small; omega
  simpa only [eq,mid,big] using h.cmp.cmp'.cmp

def masksOf (t u : ℕ) : I → ℕ := ![one t,two t,three t,one u,two u,three u]
theorem unpack (h : Bad ![a,b,c,d,e,f]) : Bad (masksOf (pack a b c) (pack d e f)) := by
  have hb : b < 64 := (h.masks 1).2
  have hc : c < 64 := (h.masks 2).2
  have he : e < 64 := (h.masks 4).2
  have hf : f < 64 := (h.masks 5).2
  have low (x : ℕ) : x &&& 63 = x % 64 := Nat.and_two_pow_sub_one_eq_mod x 6
  convert h using 1
  funext i
  fin_cases i <;> simp [masksOf,one,two,three,pack,low,Nat.shiftRight_eq_div_pow] <;> omega

def mapped (g : ℕ × ℕ) (j : I) : I :=
  ⟨Enum.low (applyMask g (2^j.val)) % 6, Nat.mod_lt _ (by decide)⟩
set_option maxHeartbeats 4000000 in
theorem perm_bits {g : ℕ × ℕ} (hg : g ∈ group) :
    ∃ f : I ≃ I, Block f ∧ ∀ n, n < 64 → ∀ j, bit (applyMask g n) j = bit n (f j) := by
  have test : group.all (fun p => decide (∀ i j, mapped p i = mapped p j → i = j) &&
      decide (∀ i, (mapped p i).val < 3 ↔ i.val < 3) &&
      decide (∀ n : Fin 64, ∀ i, bit (applyMask p n) (mapped p i) = bit n i)) = true := by
    decide +kernel
  have facts := List.all_eq_true.mp test g hg
  simp only [Bool.and_eq_true,decide_eq_true_eq] at facts
  let q := Equiv.ofBijective (mapped g) (Finite.injective_iff_bijective.mp
    (fun i j => facts.1.1 i j))
  refine ⟨q.symm,?_,?_⟩
  · intro i
    have eq : (q (q.symm i)).val < 3 ↔ (q.symm i).val < 3 := facts.1.2 _
    simpa using eq.symm
  · intro n hn j
    have eq : bit (applyMask g n) (q (q.symm j)) = bit n (q.symm j) := facts.2 ⟨n,hn⟩ _
    simpa using eq


theorem Bad.columns {m : I → ℕ} (h : Bad m) {g} (hg : g ∈ group) :
    Bad (fun i => applyMask g (m i)) := by
  obtain ⟨q,hq,eq⟩ := perm_bits hg
  exact h.move (e := Equiv.refl _) (.inl (fun _ => Iff.rfl)) hq
    (fun i => ((h.masks i).info.2 g hg).1) (fun i => ((h.masks i).info.2 g hg).2)
    (fun i => eq _ (h.masks i).2)

theorem move_reach {r s t u} (h : Bad (masksOf r s)) (p : Reach r s t u) :
    Bad (masksOf t u) := by
  induction p with
  | start => exact h
  | swap _ ih => exact Bad.swap ih
  | @permute t u g _ hg ih =>
    have b : Bad ![applyMask g (one t),applyMask g (two t),applyMask g (three t),
        applyMask g (one u),applyMask g (two u),applyMask g (three u)] := by
      convert ih.columns hg using 1
      funext i
      fin_cases i <;> rfl
    exact unpack b.sort.swap.sort.swap

theorem sorted_bad (h : Bad ![a,b,c,d,e,f]) (ab : a ≤ b) (bc : b ≤ c)
    (de : d ≤ e) (ef : e ≤ f) : ∃ t u, Bad (masksOf t u) ∧ Accounted (encode t u) := by
  have ha : Mask a := h.masks 0
  have hb : Mask b := h.masks 1
  have hc : Mask c := h.masks 2
  have hd : Mask d := h.masks 3
  have he : Mask e := h.masks 4
  have hf : Mask f := h.masks 5
  have cnt := h.count
  simp [Fin.sum_univ_six] at cnt
  have pa := ha.info.1
  have pb := hb.info.1
  have pc := hc.info.1
  have pd := hd.info.1
  have pe := he.info.1
  have pf := hf.info.1
  have l : Enum.Rows (pop a+pop b+pop c-3) (pack a b c) :=
    ⟨a,b,c,ha,hb,hc,ab,bc,by omega,rfl⟩
  have r : Enum.Rows (pop d+pop e+pop f-3) (pack d e f) :=
    ⟨d,e,f,hd,he,hf,de,ef,by omega,rfl⟩
  obtain ⟨t,u,p,ok⟩ := all_supports l r (by omega)
  exact ⟨t,u,move_reach (unpack h) p,ok⟩

theorem canonical_bad {m} (h : Bad m) :
    ∃ t u, Bad (masksOf t u) ∧ Accounted (encode t u) := by
  have b : Bad ![m 0,m 1,m 2,m 3,m 4,m 5] := by
    convert h using 1
    funext i
    fin_cases i <;> rfl
  apply sorted_bad b.sort.swap.sort.swap <;> simp only [small,mid,big] <;> omega

end
end TriangularDuopyramid.Wiring
