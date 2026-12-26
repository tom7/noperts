module

public import Compact.Forms

@[expose] public section

/-!
# The arithmetic of the checker: contacts and supports

A leaf has eight places for contacts: `γ i s` is coordinate `i` of the vector `c_s`, and `x s` is its vertex. Three more places hold the columns of the matrix
`∑ c_s x_sᵀ` (`cols`). So coordinate `i` of the cross products with the view is one number with 11 · 4 digits, for the places and the corner views.
This file has the facts about reading the contacts (`contacts_spec`), the cross products (`dirs_spec`, `wmat_spec`), and the outer supports (`supp_spec`).
-/

set_option linter.concreteInstances false

namespace Compact.Kernel


set_option exponentiation.threshold 100000

open Finset

variable {P : Solid}

theorem sh_cast {x : ℤ} (h : x.natAbs ≤ P.m) : ((sh P x : ℕ) : ℤ) = x + P.m := by
  show (((x + (P.m : ℤ)).toNat : ℕ) : ℤ) = _
  exact Int.toNat_of_nonneg (by omega)

variable [Lane]

/-! ### Reading the contacts -/

/-- The digits are large enough for the solid. -/
def _root_.Compact.Solid.Fits (P : Solid) : Prop := 2 ^ (74 + 16) * P.m + 2 ^ 83 * P.unit < 2 ^ top

theorem _root_.Compact.Solid.Fits.lt_top (h : P.Fits) : 90 < top := by
  have := P.m_pos
  unfold Solid.Fits at h
  exact (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp (by omega)

/-- What a contact with the vertex `v` at the place `s` adds to the three numbers, for a coordinate 1. -/
def place (P : Solid) (s : ℕ) (v : Pt) : ZMod M1 := Bz (ZMod M1) ^ (4 * s) + (mat P v : ℕ)

/-- The contacts in three numbers. The places from 1 to `j` are free. -/
structure Conts (P : Solid) (x : ℕ → Pt) (γ : ℕ → ℕ → ℤ) (j C0 C1 C2 : ℕ) : Prop where
  c0 : (C0 : ZMod M1) = ∑ s ∈ range 8, γ 0 s * place P s (x s)
  c1 : (C1 : ZMod M1) = ∑ s ∈ range 8, γ 1 s * place P s (x s)
  c2 : (C2 : ZMod M1) = ∑ s ∈ range 8, γ 2 s * place P s (x s)
  mem : ∀ s, x s ∈ P.pts
  sum : ∀ i, ∑ s ∈ range 8, γ i s = 0
  free : ∀ i s, 1 ≤ s → s ≤ j → γ i s = 0
  bound : ∀ i s, |γ i s| ≤ (7 - j) * 2 ^ 15

/-- One more contact. -/
theorem sum_place (γ : ℕ → ℤ) (x : ℕ → Pt) (z : ℤ) (v : Pt) {j : ℕ} (hj : j < 7) (h : γ (j + 1) = 0) :
    ∑ s ∈ range 8, (γ s : ZMod M1) * place P s (x s) + z * (place P (j + 1) v + (-1) * place P 0 (x 0)) =
      ∑ s ∈ range 8, ((γ s + ((if s = j + 1 then z else 0) - if s = 0 then z else 0) : ℤ) : ZMod M1) * place P s (Function.update x (j + 1) v s) := by
  interval_cases j <;> simp [sum_range_succ, Function.update, h] <;> ring

theorem contact_spec {e j D C0 C1 C2 : ℕ} {v : Pt} {x : ℕ → Pt} {γ : ℕ → ℕ → ℤ} (he : e < 16) (hj : j ≤ 7) (hv : v ∈ P.pts) (H : Conts P x γ j C0 C1 C2)
    {k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (h : contact P (Nat.add e 1) (Nat.mul N1 (Nat.pow 2 e)) (Nat.add 1 (mat P (x 0))) v j D C0 C1 C2 k = true) :
    ∃ x' γ' j' D' C0' C1' C2', k j' D' C0' C1' C2' = true ∧ x' 0 = x 0 ∧ j' ≤ 7 ∧ Conts P x' γ' j' C0' C1' C2' := by
  unfold contact at h
  split at h
  · exact absurd h (by simp)
  next j =>
  have p15 : 2 ^ e ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- one coordinate
  have dig : ∀ c i : ℕ, ∃ z : ℤ, |z| ≤ 2 ^ 15 ∧
      ((Nat.mul (Nat.add (fld c (Nat.add e 1) i) (Nat.mul N1 (Nat.pow 2 e)))
        (sb (Nat.add (L (Nat.mul 4 (Nat.succ j))) (mat P v)) (Nat.add 1 (mat P (x 0)))) : ℕ) : ZMod M1) =
        z * (place P (j + 1) v + (-1) * place P 0 (x 0)) := by
    intro c i
    have h1 : fld c (Nat.add e 1) i < 2 * 2 ^ e := (Nat.mod_lt _ (Nat.two_pow_pos (e + 1))).trans_eq (by rw [pow_succ, mul_comm])
    generalize fld c (Nat.add e 1) i = y at h1
    refine ⟨(y : ℤ) - (2 ^ e : ℕ), by rw [abs_le]; constructor <;> omega, ?_⟩
    rw [natMul, natAdd y, natMul, natAdd, natAdd, Nat.cast_mul, sb_cast, Nat.cast_add, Nat.cast_mul, N1_cast, Nat.cast_add, Nat.cast_add, L_cast,
      show Nat.pow 2 e = 2 ^ e from rfl, natMul, Nat.succ_eq_add_one]
    unfold place
    push_cast
    ring
  unfold add3 at h
  set c := Nat.mod D (Nat.pow 2 (Nat.mul 3 (Nat.add e 1)))
  obtain ⟨z0, b0, e0⟩ := dig c 0
  obtain ⟨z1, b1, e1⟩ := dig c 1
  obtain ⟨z2, b2, e2⟩ := dig c 2
  set z : ℕ → ℤ := fun i => match i with | 0 => z0 | 1 => z1 | _ => z2 with hz
  have bz : ∀ i, |z i| ≤ 2 ^ 15 := fun i => by rw [hz]; dsimp only; split <;> assumption
  have f : ∀ i, γ i (j + 1) = 0 := fun i => H.free i (j + 1) (by omega) le_rfl
  refine ⟨Function.update x (j + 1) v, fun i s => γ i s + ((if s = j + 1 then z i else 0) - if s = 0 then z i else 0), j, _, _, _, _, h, by simp, by omega, ?_⟩
  constructor
  · rw [natAdd, Nat.cast_add, e0, H.c0]; exact sum_place _ x z0 v (by omega) (f 0)
  · rw [natAdd, Nat.cast_add, e1, H.c1]; exact sum_place _ x z1 v (by omega) (f 1)
  · rw [natAdd, Nat.cast_add, e2, H.c2]; exact sum_place _ x z2 v (by omega) (f 2)
  · intro s
    rcases eq_or_ne s (j + 1) with rfl | hs
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hs]; exact H.mem s
  · intro i
    simp only [sum_add_distrib, H.sum, sum_sub_distrib, sum_ite_eq', mem_range, show j + 1 < 8 by omega, ite_true, show 0 < 8 by norm_num, sub_self, add_zero]
  · intro i s h1 h2
    simp only [H.free i s h1 (by omega), show s ≠ j + 1 by omega, show s ≠ 0 by omega, ite_false, sub_self, add_zero]
  · intro i s
    refine (abs_add_le _ _).trans ?_
    have b := H.bound i s
    have : |(if s = j + 1 then z i else 0) - if s = 0 then z i else 0| ≤ 2 ^ 15 := by
      have := bz i
      norm_num at this
      split <;> split <;> simp [this]
    push_cast at b
    linarith

theorem contacts_spec {e : ℕ} (he : e < 16) {v₀ : Pt} (k : ℕ → ℕ → ℕ → ℕ → Bool) :
    ∀ (l : List Pt), (∀ v ∈ l, v ∈ P.pts) → ∀ (m j D C0 C1 C2 : ℕ) (x : ℕ → Pt) (γ : ℕ → ℕ → ℤ), x 0 = v₀ → j ≤ 7 → Conts P x γ j C0 C1 C2 →
      contacts P (Nat.add e 1) (Nat.mul N1 (Nat.pow 2 e)) (Nat.add 1 (mat P v₀)) k l m j D C0 C1 C2 = true →
      ∃ x' γ' j' D' C0' C1' C2', k D' C0' C1' C2' = true ∧ Conts P x' γ' j' C0' C1' C2'
  | [], _, _, j, _, _, _, _, x, γ, _, _, H, h => ⟨x, γ, j, _, _, _, _, h, H⟩
  | v :: l, hl, m, j, D, C0, C1, C2, x, γ, hx, hj, H, h => by
    have hl' : ∀ v ∈ l, v ∈ P.pts := fun v h => hl v (List.mem_cons_of_mem _ h)
    change (match Nat.mod m 2 with
      | 0 => contacts P _ _ _ k l (Nat.shiftRight m 1) j D C0 C1 C2
      | .succ _ => contact P _ _ _ v j D C0 C1 C2 (contacts P _ _ _ k l (Nat.shiftRight m 1))) = true at h
    split at h
    · exact contacts_spec he k l hl' _ _ _ _ _ _ x γ hx hj H h
    · rw [← hx] at h
      obtain ⟨x', γ', j', D', C0', C1', C2', h, h0, hj', H'⟩ := contact_spec he hj (hl v List.mem_cons_self) H h
      rw [← h0] at h
      exact contacts_spec he k l hl' _ _ _ _ _ _ x' γ' rfl hj' H' h

/-! ### The cross products -/

/-- The coordinates of the contacts, and after them the rows of the matrix. -/
def cols (x : ℕ → Pt) (γ : ℕ → ℕ → ℤ) (i s : ℕ) : ℤ := if s < 8 then γ i s else ∑ t ∈ range 8, γ i t * coord (s - 8) (x t)

/-- The three numbers have the digits `cols`. -/
theorem cols_cast {x : ℕ → Pt} {γ : ℕ → ℕ → ℤ} (hx : ∀ s, x s ∈ P.pts) (hγ : ∀ i, ∑ s ∈ range 8, γ i s = 0) (i : ℕ) :
    ∑ s ∈ range 8, γ i s * place P s (x s) = ∑ s ∈ range 11, Bz (ZMod M1) ^ (4 * s) * (cols x γ i s : ZMod M1) := by
  have hs : ∀ l s, ((sh P (coord l (x s)) : ℕ) : ZMod M1) = coord l (x s) + P.m := fun l s => by
    rw [← Int.cast_natCast (R := ZMod M1), sh_cast (P.coord_le (hx s) l)]; push_cast; rfl
  have hm : ∀ s, ((mat P (x s) : ℕ) : ZMod M1) = (coord 0 (x s) + P.m) * Bz (ZMod M1) ^ 32 + (coord 1 (x s) + P.m) * Bz (ZMod M1) ^ 36 +
      (coord 2 (x s) + P.m) * Bz (ZMod M1) ^ 40 := fun s => by
    rw [← hs, ← hs, ← hs]; unfold mat; push_cast; rw [L_cast, L_cast, L_cast]; rfl
  have h0 : ∑ s ∈ range 8, (γ i s : ZMod M1) = 0 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod M1) (hγ i)
  simp only [place, hm]
  simp only [sum_range_succ, sum_range_zero, cols] at h0 ⊢
  norm_num
  linear_combination (P.m * Bz (ZMod M1) ^ 32 + P.m * Bz (ZMod M1) ^ 36 + P.m * Bz (ZMod M1) ^ 40 : ZMod M1) * h0

/-- The number for a coordinate `d` of the directions. -/
def dg (d : ℕ → ℕ → ℤ) : ℕ := pk (top + 1) 32 fun k => (d (k / 4) (k % 4) + (2 ^ 34 : ℕ)).toNat

/-- The bias at the place `s`. -/
def bias (s : ℕ) : ℕ := if s < 8 then 2 ^ 34 else 2 ^ top

theorem bias_le (ht : 34 ≤ top) (s : ℕ) : bias s ≤ 2 ^ top := by
  unfold bias; split; exacts [Nat.pow_le_pow_right (by norm_num) ht, le_rfl]

theorem crb_spec (ht : 34 ≤ top) {n1 C2 n2 C1 : ℕ} {ν1 ν2 γ1 γ2 : ℕ → ℤ} (h1 : (n1 : ZMod M1) = P4 ν1) (h2 : (n2 : ZMod M1) = P4 ν2)
    (k1 : (C1 : ZMod M1) = ∑ s ∈ range 11, Bz (ZMod M1) ^ (4 * s) * (γ1 s : ZMod M1)) (k2 : (C2 : ZMod M1) = ∑ s ∈ range 11, Bz (ZMod M1) ^ (4 * s) * (γ2 s : ZMod M1))
    (hb : ∀ s < 11, ∀ v < 4, |ν1 v * γ2 s - ν2 v * γ1 s| < bias s) :
    crb n1 C2 n2 C1 = pk (top + 1) 44 fun k => (ν1 (k % 4) * γ2 (k / 4) - ν2 (k % 4) * γ1 (k / 4) + bias (k / 4)).toNat := by
  refine mod_digits le_rfl (fun k => ν1 (k % 4) * γ2 (k / 4) - ν2 (k % 4) * γ1 (k / 4)) (fun k => bias (k / 4)) (fun i hi => ?_) ?_
  · have := abs_lt.mp (hb (i / 4) (by omega) (i % 4) (by omega))
    have := bias_le ht (i / 4)
    constructor <;> omega
  · have hB : ((beta : ℕ) : ZMod M1) = 2 ^ 34 * ((one16 : ℕ) * (1 + Bz (ZMod M1) ^ 16)) +
        2 ^ top * (one4 : ℕ) * (Bz (ZMod M1) ^ 32 + Bz (ZMod M1) ^ 36 + Bz (ZMod M1) ^ 40) := by
      unfold beta beta32 one32; push_cast; rw [R1_cast, L_cast, L_cast, L_cast]; norm_num
    rw [natAdd, Nat.cast_add, sb_cast, natMul, natMul, Nat.cast_mul, Nat.cast_mul, h1, h2, k1, k2, hB, one16_cast, one4_cast]
    unfold P4
    simp only [sum_range_succ, sum_range_zero, bias]
    norm_num
    ring

section
variable {e : ℕ → ℕ → ℤ}

/-- The digits for the contacts. -/
theorem dirs_spec (ht : 34 ≤ top) (he : ∀ s < 11, ∀ v < 4, |e s v| < bias s) : dirs (pk (top + 1) 44 fun k => (e (k / 4) (k % 4) + bias (k / 4)).toNat) = dg e := by
  have h := (pk_parts (b := top + 1) (m := 32) (n := 12) (f := fun k => (e (k / 4) (k % 4) + bias (k / 4)).toNat) fun i hi => by
    have := abs_lt.mp (he (i / 4) (by omega) (i % 4) (by omega))
    have := bias_le ht (i / 4)
    omega).1
  unfold dirs dg
  rw [L_eq]
  refine h.trans (pk_congr fun k hk => ?_)
  rw [show bias (k / 4) = 2 ^ 34 from ite_eq_left (by omega)]

/-- The digits for the matrix. -/
theorem wmat_spec (ht : 34 ≤ top) (he : ∀ s < 11, ∀ v < 4, |e s v| < bias s) {l : ℕ} (hl : l < 3) :
    ((wmat (pk (top + 1) 44 fun k => (e (k / 4) (k % 4) + bias (k / 4)).toNat) l : ℕ) : ZMod M1) = P4 (e (8 + l)) := by
  set f : ℕ → ℕ := fun k => (e (k / 4) (k % 4) + bias (k / 4)).toNat with hf
  have lt : ∀ i < 44, f i < 2 ^ (top + 1) := fun i hi => by
    have := abs_lt.mp (he (i / 4) (by omega) (i % 4) (by omega))
    have := bias_le ht (i / 4)
    rw [hf]; dsimp only; omega
  have h1 := (pk_parts (b := top + 1) (m := 32 + 4 * l) (n := 4 + (8 - 4 * l)) (f := f) fun i hi => lt i (by omega)).2
  have h2 := (pk_parts (b := top + 1) (m := 4) (n := 8 - 4 * l) (f := fun i => f (32 + 4 * l + i)) fun i hi => lt _ (by omega)).1
  rw [show 32 + 4 * l + (4 + (8 - 4 * l)) = 44 by omega] at h1
  show ((pk (top + 1) 44 f >>> ((top + 1) * (32 + 4 * l)) % X4 + N1 * (2 ^ top * one4) : ℕ) : ZMod M1) = _
  rw [show X4 = 2 ^ ((top + 1) * 4) by unfold X4; exact L_eq 4, h1, h2, Nat.cast_add, Nat.cast_mul, N1_cast, Nat.cast_mul, one4_cast, pk_cast]
  have d : ∀ v ∈ range 4, ((2 : ZMod M1) ^ (top + 1)) ^ v * ((f (32 + 4 * l + v) : ℕ) : ZMod M1) = Bz (ZMod M1) ^ v * (e (8 + l) v + 2 ^ top) := by
    intro v hv
    have hv := mem_range.mp hv
    have h := abs_lt.mp (he (8 + l) (by omega) v hv)
    have hb : bias (8 + l) = 2 ^ top := ite_eq_right (by omega)
    rw [hf]; dsimp only
    rw [show (32 + 4 * l + v) / 4 = 8 + l by omega, show (32 + 4 * l + v) % 4 = v by omega, ← Int.cast_natCast (R := ZMod M1), Int.toNat_of_nonneg (by omega), hb]
    push_cast; norm_num
  rw [sum_congr rfl d]
  unfold P4
  simp only [sum_range_succ, sum_range_zero]
  push_cast
  ring
end

/-! ### The outer supports -/

theorem tops_pk : ∀ k : ℕ, tops k = pk (top + 1) (32 * 2 ^ k) fun _ => 2 ^ top
  | 0 => T32_eq
  | k + 1 => by
    show tops k * (1 + L (32 * 2 ^ k)) = _
    rw [show 32 * 2 ^ (k + 1) = 32 * 2 ^ k + 32 * 2 ^ k by ring, pk_split, tops_pk k, L_eq]
    ring

/-- The largest digits over all vertices. -/
theorem maxes_pk {B : ℕ} (hB : B ≤ 2 ^ top) : ∀ (k : ℕ) (g : ℕ → ℕ), (∀ i < 32 * 2 ^ k, g i < B) →
    ∃ g' : ℕ → ℕ, maxes k (pk (top + 1) (32 * 2 ^ k) g) = pk (top + 1) 32 g' ∧ (∀ i < 32, g' i < B) ∧ ∀ i < 32, ∀ j < 2 ^ k, g (32 * j + i) ≤ g' i
  | 0, g, h => ⟨g, rfl, fun i hi => h i (by omega), fun i _ j hj => by rw [show 32 * j + i = i by omega]⟩
  | k + 1, g, h => by
    have h2 : 32 * 2 ^ (k + 1) = 32 * 2 ^ k + 32 * 2 ^ k := by ring
    rw [h2] at h ⊢
    obtain ⟨g', e, hg', le⟩ := maxes_pk hB k (fun i => max (g (32 * 2 ^ k + i)) (g i)) fun i hi => max_lt (h _ (by omega)) (h _ (by omega))
    refine ⟨g', ?_, hg', fun i hi j hj => ?_⟩
    · rw [← e, ← half_pk fun i hi => (h i hi).trans_le hB, ← tops_pk]
      rfl
    · rcases lt_or_ge j (2 ^ k) with hj' | hj'
      · exact (le_max_right _ _).trans (le i hi j hj')
      · have := (le_max_left _ _).trans (le i hi (j - 2 ^ k) (by rw [pow_succ] at hj; omega))
        rwa [show 32 * 2 ^ k + (32 * (j - 2 ^ k) + i) = 32 * j + i by omega] at this

theorem supp_spec (hP : P.Fits) {d : ℕ → ℕ → ℕ → ℤ} (hd : ∀ i, ∀ s < 8, ∀ v < 4, |d i s v| < 2 ^ 34) (h0 : ∀ i v, ∑ s ∈ range 8, d i s v = 0) :
    ∃ m : ℕ → ℕ → ℤ, (∀ s < 8, ∀ v < 4, ∀ y ∈ P.pts, d 0 s v * coord 0 y + d 1 s v * coord 1 y + d 2 s v * coord 2 y ≤ m s v) ∧
      (∀ v < 4, |∑ s ∈ range 8, m s v| ≤ 2 ^ 42 * P.m) ∧
      ((Nat.mul N1 (Nat.add (supp P (dg (d 0)) (dg (d 1)) (dg (d 2))) (hoff P)) : ℕ) : ZMod M1) = P4 fun v => -∑ s ∈ range 8, m s v := by
  have hm := P.m_pos
  have hT : 2 ^ 42 * P.m < 2 ^ top := by unfold Solid.Fits at hP; omega
  -- the digits of the directions, and the coordinates of the vertices with the bias
  set x : ℕ → ℕ → ℕ := fun i k => (d i (k / 4) (k % 4) + (2 ^ 34 : ℕ)).toNat with hx
  have xl : ∀ i, ∀ k < 32, x i k < 2 ^ 35 := fun i k hk => by
    have := abs_lt.mp (hd i (k / 4) (by omega) (k % 4) (by omega)); rw [hx]; dsimp only; push_cast; omega
  have xc : ∀ i, ∀ s < 8, ∀ v < 4, ((x i (4 * s + v) : ℕ) : ℤ) = d i s v + 2 ^ 34 := fun i s hs v hv => by
    have := abs_lt.mp (hd i s hs v hv)
    rw [hx]; dsimp only
    rw [show (4 * s + v) / 4 = s by omega, show (4 * s + v) % 4 = v by omega, Int.toNat_of_nonneg (by push_cast; omega)]; push_cast; rfl
  set y : ℕ → ℕ → ℕ := fun i j => sh P (coord i (pick P.pts j)) with hy
  have yc : ∀ i j, ((y i j : ℕ) : ℤ) = coord i (pick P.pts j) + P.m := fun i j => sh_cast (P.coord_le (pick_mem j P.pts_ne) i)
  have yl : ∀ i j, y i j ≤ 2 * P.m := fun i j => by have := yc i j; have := P.coord_le (pick_mem j P.pts_ne) i; omega
  set w : ℕ → ℕ := fun j => 6 * P.m - (y 0 j + y 1 j + y 2 j) with hw
  set g : ℕ → ℕ := fun l => x 0 (l % 32) * y 0 (l / 32) + x 1 (l % 32) * y 1 (l / 32) + (x 2 (l % 32) * y 2 (l / 32) + 2 ^ 34 * w (l / 32)) with hg
  have g39 : ∀ l, g l < 2 ^ 39 * P.m := by
    intro l
    have b : ∀ i, x i (l % 32) * y i (l / 32) ≤ 2 ^ 35 * (2 * P.m) := fun i => Nat.mul_le_mul (xl i _ (by omega)).le (yl i _)
    have b0 := b 0; have b1 := b 1; have b2 := b 2
    have b3 : w (l / 32) ≤ 6 * P.m := Nat.sub_le _ _
    rw [hg]; dsimp only; omega
  have eg : Nat.add (Nat.add (Nat.mul (dg (d 0)) (Kv P 0)) (Nat.mul (dg (d 1)) (Kv P 1))) (Nat.add (Nat.mul (dg (d 2)) (Kv P 2)) (Kc P)) = pk (top + 1) (32 * 2 ^ P.bits) g := by
    have h : beta32 = pk (top + 1) 32 fun _ => 2 ^ 34 := by unfold beta32; exact mul_one32 _
    have e : ∀ i, dg (d i) * Kv P i = pk ((top + 1) * 32) (2 ^ P.bits) fun j => pk (top + 1) 32 fun k => x i k * y i j := by
      intro i
      unfold Kv
      rw [mul_comm, pk_mul]
      refine pk_congr fun j _ => ?_
      rw [mul_comm]; exact pk_mul _ _ _
    have e' : Kc P = pk ((top + 1) * 32) (2 ^ P.bits) fun j => pk (top + 1) 32 fun _ => 2 ^ 34 * w j := by
      unfold Kc
      rw [h]
      refine pk_congr fun j _ => ?_
      rw [mul_comm]; exact pk_mul _ _ _
    show dg (d 0) * Kv P 0 + dg (d 1) * Kv P 1 + (dg (d 2) * Kv P 2 + Kc P) = _
    rw [e, e, e, e', pk_add, pk_add, pk_add, ← pk_nest 32]
    refine pk_congr fun j _ => ?_
    rw [pk_add, pk_add, pk_add]
    refine pk_congr fun k hk => ?_
    rw [hg]; dsimp only
    rw [show (32 * j + k) / 32 = j by omega, show (32 * j + k) % 32 = k by omega]
  obtain ⟨M, eM, lM, dom⟩ := maxes_pk (B := 2 ^ 39 * P.m) (by omega) P.bits g fun i _ => g39 i
  have es : supp P (dg (d 0)) (dg (d 1)) (dg (d 2)) = pk (top + 1) 4 fun v => ∑ s ∈ range 8, M (4 * s + v) := by
    unfold supp
    rw [eg, eM]
    rw [show pk (top + 1) 32 M = pk (top + 1) (16 + 16) M from rfl, hadd_pk (m := 16) fun i hi => by have := lM i hi; omega]
    rw [show (16 : ℕ) = 8 + 8 from rfl, hadd_pk (m := 8) fun i hi => by
      have := lM (8 + 8 + i) (by omega); have := lM i (by omega); omega]
    rw [show pk (top + 1) 8 = pk (top + 1) (4 + 4) from rfl, hadd_pk (m := 4) fun i hi => by
      have := lM (8 + 8 + (8 + i)) (by omega); have := lM (8 + i) (by omega); have := lM (8 + 8 + i) (by omega); have := lM i (by omega); omega]
    refine pk_congr fun v _ => ?_
    simp only [sum_range_succ, sum_range_zero]
    ring_nf
  refine ⟨fun s v => (M (4 * s + v) : ℤ) - 6 * P.m * 2 ^ 34 - P.m * (d 0 s v + d 1 s v + d 2 s v), ?_, ?_, ?_⟩
  · intro s hs v hv p hp
    obtain ⟨j, hj, rfl⟩ := exists_pick hp
    have h := dom (4 * s + v) (by omega) j (hj.trans_le P.length_le)
    rw [hg] at h; dsimp only at h
    rw [show (32 * j + (4 * s + v)) / 32 = j by omega, show (32 * j + (4 * s + v)) % 32 = 4 * s + v by omega] at h
    have hk : (w j : ℤ) = 6 * P.m - (y 0 j + y 1 j + y 2 j) := by
      have := yl 0 j; have := yl 1 j; have := yl 2 j
      rw [hw]; dsimp only; rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have h' : ((x 0 (4 * s + v) * y 0 j + x 1 (4 * s + v) * y 1 j + (x 2 (4 * s + v) * y 2 j + 2 ^ 34 * w j) : ℕ) : ℤ) ≤ M (4 * s + v) := by exact_mod_cast h
    push_cast at h'
    rw [xc 0 s hs v hv, xc 1 s hs v hv, xc 2 s hs v hv, hk, yc, yc, yc] at h'
    linarith
  all_goals
    have hs : ∀ v, ∑ s ∈ range 8, ((M (4 * s + v) : ℤ) - 6 * P.m * 2 ^ 34 - P.m * (d 0 s v + d 1 s v + d 2 s v)) = ∑ s ∈ range 8, (M (4 * s + v) : ℤ) - 48 * P.m * 2 ^ 34 := fun v => by
      have a0 := h0 0 v; have a1 := h0 1 v; have a2 := h0 2 v
      simp only [sum_range_succ, sum_range_zero] at a0 a1 a2 ⊢
      linear_combination -(P.m : ℤ) * (a0 + a1 + a2)
    simp only [hs]
  · intro v hv
    have a := fun s (hs : s < 8) => lM (4 * s + v) (by omega)
    simp only [sum_range_succ, sum_range_zero]
    have := a 0; have := a 1; have := a 2; have := a 3; have := a 4; have := a 5; have := a 6; have := a 7
    rw [abs_le]; constructor <;> omega
  · rw [natMul, natAdd, es, Nat.cast_mul, N1_cast, Nat.cast_add, pk_cast]
    have hh : ((hoff P : ℕ) : ZMod M1) = -(48 * P.m * 2 ^ 34) * (1 + Bz (ZMod M1) + Bz (ZMod M1) ^ 2 + Bz (ZMod M1) ^ 3) := by
      unfold hoff; rw [Nat.cast_mul, N1_cast, Nat.cast_mul, Nat.cast_mul, one4_cast]; push_cast; ring
    rw [hh]
    unfold P4
    simp only [sum_range_succ, sum_range_zero]
    push_cast
    ring

end Compact.Kernel

end
