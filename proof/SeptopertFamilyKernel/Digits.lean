module

public import MathlibSubset
public import SeptopertFamilyKernel.Check

/-!
# Numbers as lists of digits

`pk b f L` is the number with the digits `f a`, for `a` in the list `L`, in the base `2 ^ b`; the first one is the lowest. If the digits are small, the
operations on numbers work digit by digit.
-/

@[expose] public section

namespace NearSept.Kernel

theorem fN_eq (n : ℕ) (k : ℕ → Bool) : fN n k = k n := by cases n <;> rfl

variable {α : Type*} {b : ℕ} {f g : α → ℕ}

/-- The number with the digits `f a`. -/
def pk (b : ℕ) (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: L => 2 ^ b * pk b f L + f a

theorem pk_congr : ∀ {L : List α}, (∀ a ∈ L, f a = g a) → pk b f L = pk b g L
  | [], _ => rfl
  | a :: L, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    rw [pk, pk, h1, pk_congr h2]

theorem pk_lt : ∀ {L : List α}, (∀ a ∈ L, f a < 2 ^ b) → pk b f L < 2 ^ (b * L.length)
  | [], _ => by simp [pk]
  | a :: L, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    have h3 := pk_lt h2
    have h4 : 2 ^ (b * (a :: L).length) = 2 ^ b * 2 ^ (b * L.length) := by
      rw [← pow_add, List.length_cons]; congr 1; ring
    rw [pk, h4]
    calc _ < 2 ^ b * pk b f L + 2 ^ b := by omega
      _ = 2 ^ b * (pk b f L + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h3

theorem pk_append (L' : List α) : ∀ L : List α, pk b f (L ++ L') = pk b f L + 2 ^ (b * L.length) * pk b f L'
  | [] => by simp [pk]
  | a :: L => by
    rw [List.cons_append, pk, pk, pk_append L' L, List.length_cons, Nat.mul_succ, pow_add]; ring

theorem pk_mul (c : ℕ) : ∀ L : List α, c * pk b f L = pk b (fun a => c * f a) L
  | [] => by simp [pk]
  | a :: L => by rw [pk, pk, ← pk_mul c L]; ring

theorem pk_add : ∀ L : List α, pk b f L + pk b g L = pk b (fun a => f a + g a) L
  | [] => by simp [pk]
  | a :: L => by rw [pk, pk, pk, ← pk_add L]; ring

theorem pk_mono : ∀ {L : List α}, (∀ a ∈ L, g a ≤ f a) → pk b g L ≤ pk b f L
  | [], _ => le_rfl
  | a :: L, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    rw [pk, pk]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (pk_mono h2)) h1

theorem pk_sub {L : List α} (h : ∀ a ∈ L, g a ≤ f a) : pk b f L - pk b g L = pk b (fun a => f a - g a) L := by
  have h1 : pk b (fun a => f a - g a) L + pk b g L = pk b f L := by
    rw [pk_add]; exact pk_congr fun a ha => Nat.sub_add_cancel (h a ha)
  omega

theorem op_step (o : ℕ → ℕ → ℕ) (p : Bool → Bool → Bool) (ho : ∀ x y i, (o x y).testBit i = p (x.testBit i) (y.testBit i))
    (hlt : ∀ x y, x < 2 ^ b → y < 2 ^ b → o x y < 2 ^ b) {x y : ℕ} (hx : x < 2 ^ b) (hy : y < 2 ^ b) (X Y : ℕ) :
    o (2 ^ b * X + x) (2 ^ b * Y + y) = 2 ^ b * o X Y + o x y := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [ho, Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy, Nat.testBit_two_pow_mul_add _ (hlt x y hx hy)]
  split <;> rw [ho]

theorem pk_lor : ∀ {L : List α}, (∀ a ∈ L, f a < 2 ^ b) → (∀ a ∈ L, g a < 2 ^ b) → pk b f L ||| pk b g L = pk b (fun a => f a ||| g a) L
  | [], _, _ => by simp [pk]
  | a :: L, h, h' => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    obtain ⟨h1', h2'⟩ := List.forall_mem_cons.mp h'
    rw [pk, pk, pk, ← pk_lor h2 h2']
    exact op_step (· ||| ·) or (fun _ _ _ => Nat.testBit_or ..) (fun _ _ => Nat.or_lt_two_pow) h1 h1' _ _

theorem pk_land : ∀ {L : List α}, (∀ a ∈ L, f a < 2 ^ b) → (∀ a ∈ L, g a < 2 ^ b) → pk b f L &&& pk b g L = pk b (fun a => f a &&& g a) L
  | [], _, _ => by simp [pk]
  | a :: L, h, h' => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    obtain ⟨h1', h2'⟩ := List.forall_mem_cons.mp h'
    rw [pk, pk, pk, ← pk_land h2 h2']
    exact op_step (· &&& ·) and (fun _ _ _ => Nat.testBit_and ..) (fun x _ _ hy => Nat.and_lt_two_pow x hy) h1 h1' _ _

theorem pk_xor : ∀ {L : List α}, (∀ a ∈ L, f a < 2 ^ b) → (∀ a ∈ L, g a < 2 ^ b) → pk b f L ^^^ pk b g L = pk b (fun a => f a ^^^ g a) L
  | [], _, _ => by simp [pk]
  | a :: L, h, h' => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    obtain ⟨h1', h2'⟩ := List.forall_mem_cons.mp h'
    rw [pk, pk, pk, ← pk_xor h2 h2']
    exact op_step (· ^^^ ·) xor (fun _ _ _ => Nat.testBit_xor ..) (fun _ _ => Nat.xor_lt_two_pow) h1 h1' _ _

theorem pk_inj : ∀ {L : List α}, (∀ a ∈ L, f a < 2 ^ b) → (∀ a ∈ L, g a < 2 ^ b) → pk b f L = pk b g L → ∀ a ∈ L, f a = g a
  | [], _, _, _ => fun _ h => absurd h List.not_mem_nil
  | a :: L, h, h', e => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    obtain ⟨h1', h2'⟩ := List.forall_mem_cons.mp h'
    rw [pk, pk] at e
    have e1 := congrArg (· % 2 ^ b) e
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1'] at e1
    rw [e1] at e
    exact List.forall_mem_cons.mpr ⟨e1, pk_inj h2 h2' (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b) (Nat.add_right_cancel e))⟩

theorem pk_eq_zero {L : List α} (h : pk b f L = 0) : ∀ a ∈ L, f a = 0 := by
  induction L with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons a L ih =>
    rw [pk, Nat.add_eq_zero_iff, Nat.mul_eq_zero] at h
    exact List.forall_mem_cons.mpr ⟨h.2, ih (h.1.resolve_left (Nat.two_pow_pos b).ne')⟩

theorem pk_testBit {j : ℕ} (hj : j < b) : ∀ {L : List α} (_ : ∀ a ∈ L, f a < 2 ^ b) (k : ℕ),
    (pk b f L).testBit (b * k + j) = true ↔ ∃ h : k < L.length, (f L[k]).testBit j = true
  | [], _, k => by simp [pk]
  | a :: L, h, k => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    rw [pk, Nat.testBit_two_pow_mul_add _ h1]
    cases k with
    | zero => simp [hj]
    | succ k =>
      have e : ¬b * (k + 1) + j < b := by rw [Nat.mul_succ]; omega
      have e' : b * (k + 1) + j - b = b * k + j := by rw [Nat.mul_succ]; omega
      rw [ite_eq_right e, e', pk_testBit hj h2 k]
      simp

theorem pk_drop (v : ℕ) (L : List α) (h : ∀ a ∈ L, f a < 2 ^ b) (hv : v ≤ L.length) : pk b f L % 2 ^ (b * v) = pk b f (L.take v) ∧
    pk b f L / 2 ^ (b * v) = pk b f (L.drop v) := by
  have h1 := pk_append (b := b) (f := f) (L.drop v) (L.take v)
  have h2 := pk_lt (L := L.take v) fun a ha => h a (List.mem_of_mem_take ha)
  rw [List.take_append_drop, List.length_take, min_eq_left hv] at h1
  rw [List.length_take, min_eq_left hv] at h2
  rw [h1]
  exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2],
    by rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h2, zero_add]⟩

/-! ## Signed digits -/

/-- The number with the digits `f a`, which can be negative, in the base `2 ^ 112`. -/
def pz (f : α → ℤ) : List α → ℤ
  | [] => 0
  | a :: L => 2 ^ 112 * pz f L + f a

theorem pz_append (f : α → ℤ) (L' : List α) : ∀ L : List α, pz f (L ++ L') = pz f L + 2 ^ (112 * L.length) * pz f L'
  | [] => by simp [pz]
  | a :: L => by
    rw [List.cons_append, pz, pz, pz_append f L' L, List.length_cons, Nat.mul_succ, pow_add]; ring

theorem pz_add (f g : α → ℤ) : ∀ L : List α, pz (fun a => f a + g a) L = pz f L + pz g L
  | [] => by simp [pz]
  | a :: L => by rw [pz, pz, pz, pz_add f g L]; ring

theorem pz_mul (c : ℤ) (f : α → ℤ) : ∀ L : List α, pz (fun a => c * f a) L = c * pz f L
  | [] => by simp [pz]
  | a :: L => by rw [pz, pz, pz_mul c f L]; ring

/-- If the digits are small and the number has no binary digit 1 at the places `111 + 112 i`, then no digit is negative. -/
theorem pz_nonneg {f : α → ℤ} : ∀ {L : List α} {V : ℕ}, (∀ a ∈ L, |f a| < 2 ^ 111) → (V : ℤ) = pz f L →
    V &&& 2 ^ 111 * pk 112 (fun _ => 1) L = 0 → ∀ a ∈ L, 0 ≤ f a
  | [], _, _, _, _ => fun _ h => absurd h List.not_mem_nil
  | a :: L, V, h, e, h0 => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    rw [abs_lt] at h1
    have e1 : 2 ^ 111 * pk 112 (fun _ : α => 1) (a :: L) = 2 ^ 112 * (2 ^ 111 * pk 112 (fun _ : α => 1) L) + 2 ^ 111 := by
      rw [pk]; ring
    have h3 : V % 2 ^ 112 < 2 ^ 112 := Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [e1, ← Nat.div_add_mod V (2 ^ 112), op_step (b := 112) (· &&& ·) and (fun _ _ _ => Nat.testBit_and ..)
      (fun x _ _ hy => Nat.and_lt_two_pow x hy) h3 (by norm_num), Nat.add_eq_zero_iff] at h0
    have h4 : V % 2 ^ 112 < 2 ^ 111 := by
      by_contra H
      have h5 : (V % 2 ^ 112).testBit 111 = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (not_lt.mp H) h3
      have h6 : (V % 2 ^ 112 &&& 2 ^ 111).testBit 111 = Nat.testBit 0 111 := by rw [h0.2]
      rw [Nat.testBit_and, h5, Nat.testBit_two_pow_self, Nat.zero_testBit] at h6
      exact absurd h6 (by decide)
    rw [pz] at e
    have e2 : f a = (V % 2 ^ 112 : ℕ) := by push_cast; omega
    refine List.forall_mem_cons.mpr ⟨by omega, pz_nonneg (V := V / 2 ^ 112) h2 ?_ (by
      have := h0.1; simp only [Nat.mul_eq_zero] at this; exact this.resolve_left (by norm_num))⟩
    push_cast at e2 ⊢
    omega

end NearSept.Kernel
