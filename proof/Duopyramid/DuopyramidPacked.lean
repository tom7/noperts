module

public import Duopyramid.DuopyramidRank

/-! Signed Kronecker substitution for homogeneous forms on a tetrahedron.
A single guard bit per lane suffices when the sum of absolute term
coefficients is below half the radix. -/

@[expose] public section
namespace TriangularDuopyramid.Packed

open Finset

def mask (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^w ||| (mask w n <<< (w+1))

private theorem mask_bit (w : ℕ) {n i : ℕ} (h : i < n) :
    (mask w n).testBit (w+i*(w+1)) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [mask,Nat.testBit_or]
    cases i with
    | zero => simp
    | succ j =>
      rw [Nat.testBit_shiftLeft, Nat.succ_mul,
        show w+(j*(w+1)+(w+1))-(w+1) = w+j*(w+1) by omega,
        ih (by omega)]
      simp [show w + (j*(w+1)+(w+1)) ≥ w+1 by omega]

private theorem low_digit (w x : ℕ) (clear : x.testBit w = false) :
    x % 2^(w+1) < 2^w := by
  let r := x % 2^(w+1)
  have hr : r < 2*2^w := by
    rw [mul_comm,← pow_succ]
    exact Nat.mod_lt _ (by positivity)
  by_contra! bad
  have one : r / 2^w = 1 :=
    Nat.div_eq_of_lt_le (by simpa [r]) (by simpa using hr)
  have bit : r.testBit w = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq,one]; decide
  simp [r,Nat.testBit_mod_two_pow,clear] at bit

/-- Peel the lowest signed coefficient first. Once it is known to be
nonnegative there is no borrow into the next lane. -/
theorem digits {w n : ℕ} (c : ℕ → ℤ) (x : ℕ)
    (repr : (x : ℤ) = ∑ i ∈ range n, c i * (2^(w+1) : ℤ)^i)
    (small : ∀ i < n, (c i).natAbs < 2^w)
    (clear : ∀ i < n, x.testBit (w+i*(w+1)) = false) :
    ∀ i < n, 0 ≤ c i := by
  induction n generalizing c x with
  | zero => simp
  | succ n ih =>
    let tail := ∑ i ∈ range n, c (i+1) * (2^(w+1) : ℤ)^i
    have eq : (x : ℤ) = c 0 + (2^(w+1) : ℤ)*tail := by
      rw [repr,sum_range_succ',add_comm,pow_zero,mul_one]
      unfold tail
      rw [Finset.mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      ring
    have lo := low_digit w x (by simpa using clear 0 (by omega))
    have hm : (↑(x % 2^(w+1)) : ℤ) = c 0 % 2^(w+1) := by
      rw [Int.natCast_emod,Int.natCast_pow,show ((2:ℕ) : ℤ) = 2 by rfl,eq,
        Int.add_mul_emod_self_left]
    have sm := small 0 (by omega)
    have pos : 0 ≤ c 0 := by
      by_contra! neg
      have h : c 0 % 2^(w+1) = c 0 + 2^(w+1) := by
        have h' : -(2^w : ℤ) < c 0 := by
          have : ((2^w : ℕ) : ℤ) = (2:ℤ)^w := by simp
          omega
        have e : 0 ≤ c 0 + (2:ℤ)^(w+1) := by rw [pow_succ]; linarith
        have a := Int.emod_eq_of_lt e (show c 0 + (2:ℤ)^(w+1) < 2^(w+1) by omega)
        simpa using a
      rw [h,pow_succ (2:ℤ)] at hm
      have : ((2^w : ℕ) : ℤ) = (2:ℤ)^w := by simp
      have lt : (↑(x % 2^(w+1)) : ℤ) < (2:ℤ)^w := by exact_mod_cast lo
      rw [hm] at lt
      omega
    have next : (↑(x / 2^(w+1)) : ℤ) = tail := by
      have lt : c 0 < (2:ℤ)^(w+1) := by
        rw [pow_succ]
        have : ((2^w : ℕ) : ℤ) = (2:ℤ)^w := by simp
        omega
      rw [Int.natCast_ediv,Int.natCast_pow,show ((2:ℕ) : ℤ) = 2 by rfl,eq]
      exact ((Int.ediv_emod_unique (by positivity : (0:ℤ) < 2^(w+1))).mpr
        ⟨rfl,pos,lt⟩).1
    intro i hi
    cases i with
    | zero => exact pos
    | succ j =>
      refine ih (fun i => c (i+1)) _ next (fun i h => small _ (by omega)) ?_ j (by omega)
      intro i h
      rw [Nat.testBit_div_two_pow,add_assoc,← Nat.succ_mul]
      exact clear _ (by omega)

/-- The last exponent is implicit once the homogeneous degree is known. -/
structure Expo where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ

def Expo.degree (a : Expo) := a.i + a.j + a.k + a.l
def Expo.key (a : Expo) := a.j + 22*a.k + 28*a.l

theorem within {a : Expo} (h : a.degree = 6) : a.key < 169 := by
  unfold Expo.degree at h
  unfold Expo.key
  omega

theorem unique {a b : Expo} (ha : a.degree = 6) (hb : b.degree = 6)
    (e : a.key = b.key) : a = b := by
  have bound : -6 ≤ (a.l : ℤ)-b.l ∧ (a.l : ℤ)-b.l ≤ 6 := by
    unfold Expo.degree at *
    omega
  have eq : a.l = b.l := by
    unfold Expo.degree Expo.key at *
    obtain ⟨l,u⟩ := bound
    generalize he : (a.l : ℤ)-b.l = delta at l u
    have lo : -6 ≤ (a.k : ℤ)-b.k := by omega
    have hi : (a.k : ℤ)-b.k ≤ 6 := by omega
    generalize hk : (a.k : ℤ)-b.k = gap at lo hi
    interval_cases delta <;> omega
  cases a
  cases b
  simp only [Expo.degree,Expo.key] at *
  congr 1 <;> omega

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ
  t : ℝ

noncomputable def Expo.val (a : Expo) (x : Point) :=
  x.x^a.i * x.y^a.j * x.z^a.k * x.t^a.l

structure Word where
  bits : ℤ
  bound : ℕ

def Word.plus (a b : Word) : Word := ⟨a.bits + b.bits, a.bound + b.bound⟩
def Word.times (a b : Word) : Word := ⟨a.bits * b.bits, a.bound * b.bound⟩
def Word.scale (k : ℤ) (a : Word) : Word := ⟨k*a.bits, k.natAbs*a.bound⟩

def check (w : ℕ) (a : Word) : Bool :=
  decide (a.bound < 2^w) && decide (0 ≤ a.bits) &&
  ((a.bits.toNat &&& mask w 169) == 0)

/-- The abstract expansion lives only in Prop. The kernel computes
just a signed evaluation and a bound on the absolute coefficient sum. -/
def Represents (w : ℕ) (x : Point) (d : ℕ) (a : Word) (v : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (m : ι → Expo) (c : ι → ℤ),
    (∀ i, (m i).degree = d) ∧
    a.bits = ∑ i, c i * (2^(w+1) : ℤ)^(m i).key ∧
    (∑ i, (c i).natAbs) ≤ a.bound ∧
    v = ∑ i, (c i : ℝ) * (m i).val x

variable {w d e : ℕ} {x : Point} {a b : Word} {u v : ℝ}

theorem Represents.plus (ha : Represents w x d a u) (hb : Represents w x d b v) :
    Represents w x d (a.plus b) (u+v) := by
  obtain ⟨ι,fi,m,c,deg,bits,bd,value⟩ := ha
  obtain ⟨κ,fj,n,g,deg',bits',bd',value'⟩ := hb
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim m n,Sum.elim c g,?_,?_,?_,?_⟩
  · rintro (i|j)
    · exact deg i
    · exact deg' j
  · simp [Word.plus,bits,bits',Fintype.sum_sum_type]
  · simpa [Word.plus,Fintype.sum_sum_type] using Nat.add_le_add bd bd'
  · simp [value,value',Fintype.sum_sum_type]

theorem Represents.scale (k : ℤ) (ha : Represents w x d a u) :
    Represents w x d (a.scale k) (k*u) := by
  obtain ⟨ι,fi,m,c,deg,bits,bd,value⟩ := ha
  refine ⟨ι,fi,m,fun i => k*c i,deg,?_,?_,?_⟩
  · simp [Word.scale,bits,Finset.mul_sum,mul_assoc]
  · simpa [Word.scale,Int.natAbs_mul,← Finset.mul_sum] using Nat.mul_le_mul_left k.natAbs bd
  · simp [value,Finset.mul_sum,mul_assoc]

def Expo.join (a b : Expo) : Expo := ⟨a.i+b.i,a.j+b.j,a.k+b.k,a.l+b.l⟩

theorem Represents.times (ha : Represents w x d a u) (hb : Represents w x e b v) :
    Represents w x (d+e) (a.times b) (u*v) := by
  obtain ⟨ι,fi,m,c,deg,bits,bd,value⟩ := ha
  obtain ⟨κ,fj,n,g,deg',bits',bd',value'⟩ := hb
  refine ⟨ι × κ,inferInstance,fun ij => (m ij.1).join (n ij.2),
    fun ij => c ij.1 * g ij.2,?_,?_,?_,?_⟩
  · rintro ⟨i,j⟩
    rw [← deg i,← deg' j]
    simp only [Expo.join,Expo.degree]
    omega
  · simp only [Word.times,bits,bits',Fintype.sum_prod_type,Finset.sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [show ((m i).join (n j)).key = (m i).key + (n j).key by
      simp only [Expo.join,Expo.key]; omega, pow_add]
    ring
  · simp only [Word.times,Fintype.sum_prod_type,Int.natAbs_mul,← Finset.mul_sum,← Finset.sum_mul]
    exact Nat.mul_le_mul bd bd'
  · simp only [value,value',Fintype.sum_prod_type,Finset.sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    simp only [Expo.val,Expo.join,pow_add,Int.cast_mul]
    ring

def Point.Nonneg (x : Point) := 0 ≤ x.x ∧ 0 ≤ x.y ∧ 0 ≤ x.z ∧ 0 ≤ x.t

theorem sound (ha : Represents w x 6 a u) (hx : x.Nonneg) (ok : check w a = true) :
    0 ≤ u := by
  classical
  obtain ⟨ι,fi,m,c,deg,bits,bd,value⟩ := ha
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨size,pos⟩,zero⟩ := ok
  let key (i : ι) := (m i).key
  let group (j : ℕ) := univ.filter (fun i => key i = j)
  let coeff (j : ℕ) := ∑ i ∈ group j, c i
  have cover (i : ι) (_ : i ∈ univ) : key i ∈ range 169 :=
    mem_range.mpr (within (deg i))
  have nonneg : ∀ j < 169, 0 ≤ coeff j := by
    apply digits coeff a.bits.toNat (w := w)
    · rw [Int.toNat_of_nonneg pos,bits,← sum_fiberwise_of_maps_to cover]
      apply sum_congr rfl
      intro j _
      unfold coeff group
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [← (mem_filter.mp hi).2]
    · intro j _
      exact lt_of_le_of_lt ((Int.natAbs_sum_le _ _).trans
        ((sum_le_sum_of_subset (filter_subset _ _)).trans bd)) size
    · intro j hj
      have z := congrArg (fun n : ℕ => n.testBit (w+j*(w+1))) zero
      simpa only [Nat.testBit_and,mask_bit w hj,Bool.and_true,Nat.zero_testBit] using z
  rw [value,← sum_fiberwise_of_maps_to cover]
  apply sum_nonneg
  intro j hj
  change 0 ≤ ∑ i ∈ group j, (c i : ℝ)*(m i).val x
  by_cases h : (group j).Nonempty
  · obtain ⟨i,hi⟩ := h
    have eq : ∑ k ∈ group j, (c k : ℝ)*(m k).val x = (coeff j : ℝ)*(m i).val x := by
      simp only [coeff,Int.cast_sum,Finset.sum_mul]
      apply sum_congr rfl
      intro k hk
      rw [unique (deg k) (deg i) ((mem_filter.mp hk).2.trans (mem_filter.mp hi).2.symm)]
    rw [eq]
    have hn := nonneg j (mem_range.mp hj)
    obtain ⟨_,_,_,_⟩ := hx
    unfold Expo.val
    positivity
  · simp [not_nonempty_iff_eq_empty.mp h]

end TriangularDuopyramid.Packed
