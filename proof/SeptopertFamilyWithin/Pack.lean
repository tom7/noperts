module

public import MathlibSubset
public import SeptopertFamilyWithin.Values

/-!
# Several polynomials in one number

`pack f L` is the number with the polynomials `f a` for the `a` in the list `L`, in the base `2 ^ 11264`.  It is linear in `f`.  If the test with `marks` says
that no digit is negative, all these polynomials are nonnegative on the cube (`pack_nonneg`).
-/

@[expose] public section

namespace NearSept.Within
variable {α : Type} {f g : α → Pol}

/-- The number of a list of polynomials. -/
noncomputable def pack (f : α → Pol) : List α → ℤ
  | [] => 0
  | a :: L => pack f L + 2 ^ (11264 * L.length) * num (f a)

theorem pack_add : ∀ L : List α, pack (fun a => f a + g a) L = pack f L + pack g L
  | [] => rfl
  | a :: L => by rw [pack, pack, pack, pack_add L, map_add]; ring

theorem pack_mul (P : Pol) : ∀ L : List α, pack (fun a => P * f a) L = num P * pack f L
  | [] => (mul_zero _).symm
  | a :: L => by rw [pack, pack, pack_mul P L, map_mul]; ring

/-- The places of all digits. -/
def cells : List α → List (α × ℕ)
  | [] => []
  | a :: L => cells L ++ (List.range 64).map (a, ·)

theorem cells_length : ∀ L : List α, (cells L).length = 64 * L.length
  | [] => rfl
  | a :: L => by rw [cells, List.length_append, cells_length L, List.length_map, List.length_range, List.length_cons]; ring

theorem mem_cells {a : α} {m : ℕ} (hm : m < 64) : ∀ {L : List α}, a ∈ L → (a, m) ∈ cells L
  | b :: L, h => by
    rw [cells, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr (List.mem_map_of_mem (List.mem_range.mpr hm))
    · exact .inl (mem_cells hm h)

theorem of_mem_cells {x : α × ℕ} : ∀ {L : List α}, x ∈ cells L → x.1 ∈ L
  | b :: L, h => by
    rw [cells, List.mem_append] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (of_mem_cells h)
    · obtain ⟨m, -, rfl⟩ := List.mem_map.mp h
      exact List.mem_cons_self

theorem pz_map {β : Type} (h : β → ℤ) (k : α → β) : ∀ L : List α, pz h (L.map k) = pz (fun a => h (k a)) L
  | [] => rfl
  | a :: L => by rw [List.map_cons, pz, pz, pz_map h k L]

theorem pack_eq {n : ℕ} {b : ℤ} (hn : n ≤ 3) : ∀ {L : List α}, (∀ a ∈ L, Bd n b (f a)) → pack f L = pz (fun x => digit (f x.1) x.2) (cells L)
  | [], _ => rfl
  | a :: L, h => by
    rw [pack, cells, pz_append, pz_map, cells_length, pack_eq hn fun b hb => h b (List.mem_cons_of_mem _ hb), num_eq (h a List.mem_cons_self) hn,
      show 176 * (64 * L.length) = 11264 * L.length by ring]

theorem pk_ones {β : Type} (b : ℕ) : ∀ L : List β, (2 ^ b - 1) * pk b (fun _ => 1) L = 2 ^ (b * L.length) - 1
  | [] => rfl
  | a :: L => by
    have ih := pk_ones b L
    have h1 := Nat.one_le_two_pow (n := b)
    have h2 := Nat.one_le_two_pow (n := b * L.length)
    rw [List.length_cons, Nat.mul_succ, pow_add, pk]
    have h3 : 1 ≤ 2 ^ (b * L.length) * 2 ^ b := Nat.mul_pos h2 h1
    zify [h1, h2, h3] at ih ⊢
    linear_combination (2 : ℤ) ^ b * ih

theorem marks_eq (L : List α) : marks L.length = 2 ^ 175 * pk 176 (fun _ => 1) (cells L) := by
  have h := pk_ones 176 (cells L)
  rw [cells_length, show 176 * (64 * L.length) = 11264 * L.length by ring] at h
  change (2 ^ (11264 * L.length) - 1) / (2 ^ 176 - 1) * 2 ^ 175 = _
  rw [← h, Nat.mul_div_cancel_left _ (by norm_num), mul_comm]

/-- **The test of the digits.** -/
theorem pack_nonneg {n : ℕ} {b : ℤ} (hn : n ≤ 3) (hb : b < 2 ^ 175) {L : List α} (h : ∀ a ∈ L, Bd n b (f a)) {V : ℕ} (hV : (V : ℤ) = pack f L)
    (h0 : V &&& marks L.length = 0) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) : ∀ a ∈ L, 0 ≤ val t (f a) := fun a ha =>
  val_nonneg (h a ha) hn ht fun _ hm => pz_nonneg (f := fun x : α × ℕ => digit (f x.1) x.2)
    (fun x hx => (abs_digit_le (h x.1 (of_mem_cells hx)) x.2).trans_lt hb) (hV.trans (pack_eq hn h)) (marks_eq L ▸ h0) _ (mem_cells hm ha)

/-- The number of one polynomial. -/
theorem num_nonneg {n : ℕ} {b : ℤ} (hn : n ≤ 3) (hb : b < 2 ^ 175) {P : Pol} (h : Bd n b P) {V : ℕ} (hV : (V : ℤ) = num P)
    (h0 : V &&& marks 1 = 0) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) : 0 ≤ val t P :=
  pack_nonneg (f := fun _ : Unit => P) (L := [()]) hn hb (fun _ _ => h) (hV.trans (by simp [pack])) h0 ht () (List.mem_singleton_self _)

end NearSept.Within
