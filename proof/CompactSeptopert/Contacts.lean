module

public import CompactSeptopert.Forms

@[expose] public section

/-!
# The arithmetic of the checker: contacts and supports

The contacts are `c_s` for `s < 8` (the eighth place is a second copy of the last vertex); the coordinate `i` of the direction `d_s = n × c_s` at the corner view
`v` is digit `4 s + v` of one number (`dg`). This file has the facts about reading the contacts (`rdc_spec`), the directions (`crb_spec`), the products with the inner
vertices (`wext_spec`), and the outer supports (`supp_spec`).
-/

set_option linter.concreteInstances false

namespace CompactSeptopert.Kernel

set_option exponentiation.threshold 100000

variable [S : Solid]

/-- Coordinate `i` of vertex `j`, plus `m`. -/
def vt (i j : ℕ) : ℕ :=
  match j with
  | 0 => if i = 0 then vA else vB
  | 1 => if i = 1 then vA else vB
  | 2 => if i = 0 then vB else if i = 1 then vB else vA
  | 3 => if i = 0 then vC else vD
  | 4 => if i = 1 then vC else vD
  | 5 => if i = 0 then vD else if i = 1 then vD else vC
  | _ => vE

theorem sh_cast {x : ℤ} (h : x.natAbs ≤ S.m) : ((sh x : ℕ) : ℤ) = x + S.m := by
  show (((x + (S.m : ℤ)).toNat : ℕ) : ℤ) = _
  exact Int.toNat_of_nonneg (by omega)
theorem sh_le {x : ℤ} (h : x.natAbs ≤ S.m) : sh x ≤ 2 * S.m := by have := sh_cast h; omega

/-! ### Reading the contacts -/

omit S in
theorem P8_step (γ : ℕ → ℤ) (z : ℤ) {s l : ℕ} (hs : s < 8) (hl : l < 8) :
    P8 γ + (z : ZMod M1) * (Bz (ZMod M1) ^ (4 * s) + (-1) * Bz (ZMod M1) ^ (4 * l)) =
      P8 fun j => γ j + ((if j = s then z else 0) - if j = l then z else 0) := by
  have e : ∀ s < 8, (z : ZMod M1) * Bz (ZMod M1) ^ (4 * s) = ∑ j ∈ Finset.range 8, Bz (ZMod M1) ^ (4 * j) * ((if j = s then z else 0 : ℤ) : ZMod M1) := by
    intro s hs
    rw [Finset.sum_eq_single s (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_range.mpr hs) h)]
    simp [mul_comm]
  rw [mul_add, e s hs, show (z : ZMod M1) * ((-1) * Bz (ZMod M1) ^ (4 * l)) = -((z : ZMod M1) * Bz (ZMod M1) ^ (4 * l)) by ring, e l hl]
  unfold P8
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by push_cast; ring

/-- The contacts in three numbers. -/
structure Conts (γ : ℕ → ℕ → ℤ) (C0 C1 C2 : ℕ) : Prop where
  c0 : (C0 : ZMod M1) = P8 (γ 0)
  c1 : (C1 : ZMod M1) = P8 (γ 1)
  c2 : (C2 : ZMod M1) = P8 (γ 2)
  sum : ∀ i, ∑ s ∈ Finset.range 8, γ i s = 0

omit S in
theorem rdc_spec {e l : ℕ} (he : e < 16) (hl : l < 8) (k : ℕ → ℕ → ℕ → ℕ → Bool) :
    ∀ (L' : List ℕ), (∀ s ∈ L', s < 8) → ∀ (m C C0 C1 C2 : ℕ) (γ : ℕ → ℕ → ℤ) (B : ℤ), Conts γ C0 C1 C2 → (∀ i s, |γ i s| ≤ B) →
      rdc (Nat.add e 1) (Nat.mul N1 (Nat.pow 2 e)) (L (Nat.mul 4 l)) k L' m C C0 C1 C2 = true →
      ∃ C' C0' C1' C2' γ', k C' C0' C1' C2' = true ∧ Conts γ' C0' C1' C2' ∧ ∀ i s, |γ' i s| ≤ B + 2 ^ 15 * L'.length
  | [], _, _, C, C0, C1, C2, γ, B, hγ, hB, h => ⟨C, C0, C1, C2, γ, h, hγ, by simpa using hB⟩
  | s :: L', hs, m, C, C0, C1, C2, γ, B, hγ, hB, h => by
    have hs' : ∀ s ∈ L', s < 8 := fun s h => hs s (List.mem_cons_of_mem _ h)
    have h8 : s < 8 := hs s List.mem_cons_self
    have h0B : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
    unfold rdc at h
    split at h
    · obtain ⟨C', C0', C1', C2', γ', h1, h2, h3⟩ := rdc_spec he hl k L' hs' _ _ _ _ _ γ B hγ hB h
      refine ⟨C', C0', C1', C2', γ', h1, h2, fun i s => (h3 i s).trans ?_⟩
      rw [List.length_cons]; push_cast; linarith
    · have p15 : 2 ^ e ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
      -- one digit
      have dig : ∀ x : ℕ, ∃ z : ℤ, |z| ≤ 2 ^ 15 ∧
          ((Nat.mul (Nat.add (Nat.mod x (Nat.pow 2 (Nat.add e 1))) (Nat.mul N1 (Nat.pow 2 e))) (sb (L (Nat.mul 4 s)) (L (Nat.mul 4 l))) : ℕ) : ZMod M1) =
            z * (Bz (ZMod M1) ^ (4 * s) + (-1) * Bz (ZMod M1) ^ (4 * l)) := by
        intro x
        have h1 : x % 2 ^ (e + 1) < 2 * 2 ^ e := (Nat.mod_lt x (Nat.two_pow_pos (e + 1))).trans_eq (by rw [pow_succ, mul_comm])
        show ∃ z : ℤ, _ ∧ ((((x % 2 ^ (e + 1)) + N1 * 2 ^ e) * sb (L (4 * s)) (L (4 * l)) : ℕ) : ZMod M1) = _
        generalize x % 2 ^ (e + 1) = y at h1
        rw [Nat.cast_mul, sb_cast, L_cast, L_cast, Nat.cast_add, Nat.cast_mul, N1_cast]
        generalize 2 ^ e = E at h1 p15
        refine ⟨(y : ℤ) - (E : ℤ), ?_, by push_cast; ring⟩
        rw [abs_le]; constructor <;> omega
      obtain ⟨z0, b0, e0⟩ := dig C
      obtain ⟨z1, b1, e1⟩ := dig (Nat.shiftRight C (Nat.add e 1))
      obtain ⟨z2, b2, e2⟩ := dig (Nat.shiftRight C (Nat.mul 2 (Nat.add e 1)))
      set z : ℕ → ℤ := fun i => match i with | 0 => z0 | 1 => z1 | _ => z2 with hz
      have bz : ∀ i, |z i| ≤ 2 ^ 15 := fun i => by rw [hz]; dsimp only; split <;> assumption
      set γ₁ : ℕ → ℕ → ℤ := fun i j => γ i j + ((if j = s then z i else 0) - if j = l then z i else 0) with hγ₁
      have hc : Conts γ₁ (Nat.add C0 _) (Nat.add C1 _) (Nat.add C2 _) :=
        ⟨by rw [natAdd, Nat.cast_add, e0, hγ.c0]; exact P8_step _ _ h8 hl, by rw [natAdd, Nat.cast_add, e1, hγ.c1]; exact P8_step _ _ h8 hl,
          by rw [natAdd, Nat.cast_add, e2, hγ.c2]; exact P8_step _ _ h8 hl, fun i => by
            rw [hγ₁]
            simp only [Finset.sum_add_distrib, hγ.sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_range, h8, hl, ite_true, sub_self, add_zero]⟩
      have hb : ∀ i j, |γ₁ i j| ≤ B + 2 ^ 15 := fun i j => by
        refine (abs_add_le _ _).trans (add_le_add (hB i j) ?_)
        have := bz i
        split <;> split <;> simp <;> linarith [abs_nonneg (z i)]
      obtain ⟨C', C0', C1', C2', γ', h1, h2, h3⟩ := rdc_spec he hl k L' hs' _ _ _ _ _ γ₁ (B + 2 ^ 15) hc hb h
      refine ⟨C', C0', C1', C2', γ', h1, h2, fun i s => (h3 i s).trans ?_⟩
      rw [List.length_cons]; push_cast; linarith

/-! ### The directions -/

/-- The digits of a coordinate of the directions. -/
def dg (d : ℕ → ℕ → ℤ) : ℕ := pk 112 32 fun k => (d (k / 4) (k % 4) + (2 ^ 34 : ℕ)).toNat

omit S in
theorem crb_spec {n1 C2 n2 C1 : ℕ} {ν1 ν2 γ1 γ2 : ℕ → ℤ} (h1 : (n1 : ZMod M1) = P4 ν1) (h2 : (n2 : ZMod M1) = P4 ν2)
    (k1 : (C1 : ZMod M1) = P8 γ1) (k2 : (C2 : ZMod M1) = P8 γ2) (hb : ∀ s < 8, ∀ v < 4, |ν1 v * γ2 s - ν2 v * γ1 s| < 2 ^ 34) :
    crb n1 C2 n2 C1 = dg fun s v => ν1 v * γ2 s - ν2 v * γ1 s := by
  refine mod_digits (by norm_num) (fun k => ν1 (k % 4) * γ2 (k / 4) - ν2 (k % 4) * γ1 (k / 4)) (2 ^ 34) (fun i hi => ?_) ?_
  · have := abs_lt.mp (hb (i / 4) (by omega) (i % 4) (by omega))
    push_cast; constructor <;> linarith [this.1, this.2]
  · have hB : ((beta32 : ℕ) : ZMod M1) = 2 ^ 34 * ((one16 : ℕ) * (1 + Bz (ZMod M1) ^ 16)) := by unfold beta32 one32; push_cast; rw [R1_cast]; norm_num
    rw [natAdd, Nat.cast_add, sb_cast, natMul, natMul, Nat.cast_mul, Nat.cast_mul, h1, h2, k1, k2, hB, one16_cast]
    unfold P4 P8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    norm_num
    ring

/-! ### Products with the inner vertices -/

omit S in
theorem conv8 {B : ℕ} (a c : ℕ → ℕ) (h : ∀ k < 8, ∑ i ∈ Finset.range (k + 1), a i * c (k - i) < 2 ^ B) :
    (pk B 8 a * pk B 8 c) >>> (B * 7) % 2 ^ B = ∑ s ∈ Finset.range 8, a s * c (7 - s) := by
  have e : pk B 8 a * pk B 8 c = pk B 7 (fun k => ∑ i ∈ Finset.range (k + 1), a i * c (k - i)) +
      2 ^ (B * 7) * (∑ s ∈ Finset.range 8, a s * c (7 - s) + 2 ^ B * pk B 7 (fun k => ∑ i ∈ Finset.range (7 - k), a (k + 1 + i) * c (7 - i))) := by
    rw [pow_mul]
    simp only [pk, Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero]
    norm_num
    ring
  rw [e, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (pk_lt fun k hk => h k (by omega)), zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 7 (by norm_num))]

omit S in
theorem dig_lt {x : ℤ} (h : |x| < 2 ^ 34) : (x + (2 ^ 34 : ℕ)).toNat < 2 ^ 35 := by
  have := abs_lt.mp h; push_cast; omega

omit S in
theorem dig_cast {x : ℤ} (h : |x| < 2 ^ 34) : (((x + (2 ^ 34 : ℕ)).toNat : ℕ) : ℤ) = x + 2 ^ 34 := by
  have := abs_lt.mp h; rw [Int.toNat_of_nonneg (by push_cast; linarith [this.1])]; push_cast; rfl

omit S in
theorem dg_blocks (d : ℕ → ℕ → ℤ) : dg d = pk 448 8 fun s => pk 112 4 fun v => (d s v + (2 ^ 34 : ℕ)).toNat := by
  unfold dg
  rw [show (448 : ℕ) = 112 * 4 from rfl, show (32 : ℕ) = 4 * 8 from rfl, ← pk_nest 4 8]
  refine pk_congr fun s _ => pk_congr fun v hv => ?_
  rw [show (4 * s + v) / 4 = s by omega, show (4 * s + v) % 4 = v by omega]

theorem wext_spec {I : ℕ} (u : ℕ → ℕ) (hI : I = pk 448 8 fun s => u (7 - s)) (hu : ∀ s < 8, u s ≤ 2 ^ 21)
    (hsum : ∑ s ∈ Finset.range 8, u s = vA + 2 * vB + (vC + 2 * vD) + 2 * vE)
    {d : ℕ → ℕ → ℤ} (hd : ∀ s < 8, ∀ v < 4, |d s v| < 2 ^ 34) :
    ((wext (dg d) I : ℕ) : ZMod M1) = P4 fun v => ∑ s ∈ Finset.range 8, d s v * u s := by
  have hX : X4 = 2 ^ 448 := by unfold X4 L; rfl
  have key : (dg d * I) >>> 3136 % X4 = ∑ s ∈ Finset.range 8, (pk 112 4 fun v => (d s v + (2 ^ 34 : ℕ)).toNat) * u s := by
    rw [hI, dg_blocks, hX]
    refine (conv8 (B := 448) _ _ fun k hk => ?_).trans (Finset.sum_congr rfl fun s hs => ?_)
    · have : ∀ i ∈ Finset.range (k + 1), (pk 112 4 fun v => (d i v + (2 ^ 34 : ℕ)).toNat) * u (7 - (k - i)) ≤ 2 ^ 372 * 2 ^ 21 := by
        intro i hi
        have hi := Finset.mem_range.mp hi
        refine Nat.mul_le_mul ?_ (hu _ (by omega))
        have h0 := dig_lt (hd i (by omega) 0 (by norm_num)); have h1 := dig_lt (hd i (by omega) 1 (by norm_num))
        have h2 := dig_lt (hd i (by omega) 2 (by norm_num)); have h3 := dig_lt (hd i (by omega) 3 (by norm_num))
        simp only [pk]
        generalize (d i 0 + (2 ^ 34 : ℕ)).toNat = y0 at *
        generalize (d i 1 + (2 ^ 34 : ℕ)).toNat = y1 at *
        generalize (d i 2 + (2 ^ 34 : ℕ)).toNat = y2 at *
        generalize (d i 3 + (2 ^ 34 : ℕ)).toNat = y3 at *
        norm_num
        omega
      refine (Finset.sum_le_card_nsmul _ _ _ this).trans_lt ?_
      rw [Finset.card_range, smul_eq_mul]
      calc (k + 1) * (2 ^ 372 * 2 ^ 21) ≤ 8 * (2 ^ 372 * 2 ^ 21) := Nat.mul_le_mul_right _ (by omega)
        _ < 2 ^ 448 := by norm_num
    · have := Finset.mem_range.mp hs
      rw [show 7 - (7 - s) = s by omega]
  show (((dg d * I) >>> 3136 % X4 + woff : ℕ) : ZMod M1) = _
  set W := vA + 2 * vB + (vC + 2 * vD) + 2 * vE with hW
  have hw : ((woff : ℕ) : ZMod M1) = -(W * 2 ^ 34) * (1 + Bz (ZMod M1) + Bz (ZMod M1) ^ 2 + Bz (ZMod M1) ^ 3) := by
    unfold woff; rw [← hW, Nat.cast_mul, N1_cast, Nat.cast_mul, Nat.cast_mul, one4_cast]; push_cast; ring
  rw [Nat.cast_add, key, hw, Nat.cast_sum]
  have hs' : ((∑ s ∈ Finset.range 8, u s : ℕ) : ZMod M1) = W := by rw [hsum]
  have e : ∀ s ∈ Finset.range 8, (((pk 112 4 fun v => (d s v + (2 ^ 34 : ℕ)).toNat) * u s : ℕ) : ZMod M1) =
      P4 (fun v => d s v * u s) + 2 ^ 34 * (1 + Bz (ZMod M1) + Bz (ZMod M1) ^ 2 + Bz (ZMod M1) ^ 3) * (u s : ZMod M1) := by
    intro s hs
    have c : ∀ v ∈ Finset.range 4, Bz (ZMod M1) ^ v * (((d s v + (2 ^ 34 : ℕ)).toNat : ℕ) : ZMod M1) = Bz (ZMod M1) ^ v * (d s v + 2 ^ 34) := by
      intro v hv
      rw [← Int.cast_natCast (R := ZMod M1), dig_cast (hd s (Finset.mem_range.mp hs) v (Finset.mem_range.mp hv))]
      norm_num
    rw [Nat.cast_mul, pk_cast, Finset.sum_congr rfl c]
    unfold P4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hs']
  have p : ∑ s ∈ Finset.range 8, P4 (fun v => d s v * u s) = P4 fun v => ∑ s ∈ Finset.range 8, d s v * u s := by
    unfold P4; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum]; push_cast; rfl
  rw [p]; ring

theorem I0_eq : I0 = pk 448 8 fun s => vt 0 (7 - s) := by
  unfold I0 L; simp only [pk, vt]; norm_num; ring
theorem I1_eq : I1 = pk 448 8 fun s => vt 1 (7 - s) := by
  unfold I1 L; simp only [pk, vt]; norm_num; ring
theorem I2_eq : I2 = pk 448 8 fun s => vt 2 (7 - s) := by
  unfold I2 L; simp only [pk, vt]; norm_num; ring
theorem vt_le' (i s : ℕ) : vt i s ≤ 2 * S.m := by
  obtain ⟨⟨ha, hb, hc, hd, he⟩, -⟩ := S.size
  unfold vt; split <;> (try split) <;> (try split) <;> exact sh_le (by assumption)
theorem vt_le (i s : ℕ) : vt i s ≤ 2 ^ 21 := by have := vt_le' i s; have := S.size.2; omega
theorem vt_sum : ∀ i < 3, ∑ s ∈ Finset.range 8, vt i s = vA + 2 * vB + (vC + 2 * vD) + 2 * vE := by
  intro i hi; interval_cases i <;> simp [Finset.sum_range_succ, vt] <;> ring

/-! ### The supports -/

/-- The bias for vertex `j`. -/
def kc (j : ℕ) : ℕ := 6 * S.m - (vt 0 j + vt 1 j + vt 2 j)

theorem K0_eq : K0 = pk (112 * 32) 8 (vt 0) := by
  unfold K0 J L; simp only [pk, vt]; norm_num; ring
theorem K1_eq : K1 = pk (112 * 32) 8 (vt 1) := by
  unfold K1 J L; simp only [pk, vt]; norm_num; ring
theorem K2_eq : K2 = pk (112 * 32) 8 (vt 2) := by
  unfold K2 J L; simp only [pk, vt]; norm_num; ring
theorem Kc_eq : Kc = pk (112 * 32) 8 (fun j => kc j * pk 112 32 fun _ => 2 ^ 34) := by
  have h : beta32 = pk 112 32 fun _ => 2 ^ 34 := by unfold beta32 one32 one16 one4 oneab R1 X1 X2 X3 X4 X8 L; decide +kernel
  have h3 : 3 * vE = vE + vE + vE := by ring
  have ha : vA + 2 * vB = vA + vB + vB := by ring
  have hb : vA + 2 * vB = vB + vA + vB := by ring
  have hc : vA + 2 * vB = vB + vB + vA := by ring
  have ha' : vC + 2 * vD = vC + vD + vD := by ring
  have hb' : vC + 2 * vD = vD + vC + vD := by ring
  have hc' : vC + 2 * vD = vD + vD + vC := by ring
  unfold Kc
  rw [← h]
  generalize beta32 = β
  have k : (fun j => kc j * β) = fun j => (match j with | 0 | 1 | 2 => 6 * S.m - (vA + 2 * vB) | 3 | 4 | 5 => 6 * S.m - (vC + 2 * vD) | _ => 6 * S.m - 3 * vE) * β := by
    funext j; unfold kc
    match j with
    | 0 => rw [ha]; rfl
    | 1 => rw [hb]; rfl
    | 2 => rw [hc]; rfl
    | 3 => rw [ha']; rfl
    | 4 => rw [hb']; rfl
    | 5 => rw [hc']; rfl
    | j + 6 => rw [h3]; rfl
  rw [k]
  generalize 6 * S.m - (vA + 2 * vB) = x
  generalize 6 * S.m - (vC + 2 * vD) = y
  generalize 6 * S.m - 3 * vE = z
  unfold J L; simp only [pk]; norm_num; ring
omit S in
theorem T64_eq : T64 = pk 112 64 fun _ => 2 ^ 111 := by unfold T64 T32 one32 one16 one4 oneab R1 X1 X2 X3 X4 X8 L; decide +kernel
omit S in
theorem T128_eq : T128 = pk 112 128 fun _ => 2 ^ 111 := by unfold T128 T64 T32 one32 one16 one4 oneab R1 X1 X2 X3 X4 X8 L; decide +kernel

theorem supp_spec {d0 d1 d2 : ℕ → ℕ → ℤ} (h0 : ∀ s < 8, ∀ v < 4, |d0 s v| < 2 ^ 34) (h1 : ∀ s < 8, ∀ v < 4, |d1 s v| < 2 ^ 34)
    (h2 : ∀ s < 8, ∀ v < 4, |d2 s v| < 2 ^ 34) :
    ∃ m : ℕ → ℕ → ℤ, (∀ s < 8, ∀ v < 4, ∀ j < 8, d0 s v * vt 0 j + d1 s v * vt 1 j + d2 s v * vt 2 j ≤ m s v) ∧
      (∀ v < 4, |∑ s ∈ Finset.range 8, m s v| ≤ 2 ^ 62) ∧
      ((Nat.mul N1 (Nat.add (supp (dg d0) (dg d1) (dg d2)) hoff) : ℕ) : ZMod M1) = P4 fun v => -∑ s ∈ Finset.range 8, m s v := by
  set x : (ℕ → ℕ → ℤ) → ℕ → ℕ := fun d k => (d (k / 4) (k % 4) + (2 ^ 34 : ℕ)).toNat with hx
  have xl : ∀ d : ℕ → ℕ → ℤ, (∀ s < 8, ∀ v < 4, |d s v| < 2 ^ 34) → ∀ k < 32, x d k < 2 ^ 35 := fun d h k hk => dig_lt (h _ (by omega) _ (by omega))
  set g : ℕ → ℕ := fun l => x d0 (l % 32) * vt 0 (l / 32) + x d1 (l % 32) * vt 1 (l / 32) + (x d2 (l % 32) * vt 2 (l / 32) + 2 ^ 34 * kc (l / 32)) with hg
  have g41 : ∀ l < 256, g l < 2 ^ 59 := by
    intro l hl
    have a0 := xl d0 h0 (l % 32) (by omega); have a1 := xl d1 h1 (l % 32) (by omega); have a2 := xl d2 h2 (l % 32) (by omega)
    have b0 := vt_le 0 (l / 32); have b1 := vt_le 1 (l / 32); have b2 := vt_le 2 (l / 32)
    have b3 : kc (l / 32) ≤ 6 * 2 ^ 20 := (Nat.sub_le _ _).trans (by have := S.size.2; omega)
    have c0 := Nat.mul_le_mul a0.le b0; have c1 := Nat.mul_le_mul a1.le b1; have c2 := Nat.mul_le_mul a2.le b2
    rw [hg]; dsimp only
    omega
  have eg : Nat.add (Nat.add (Nat.mul (dg d0) K0) (Nat.mul (dg d1) K1)) (Nat.add (Nat.mul (dg d2) K2) Kc) = pk 112 (128 + 128) g := by
    have e : ∀ (d : ℕ → ℕ → ℤ) (i : ℕ), dg d * pk (112 * 32) 8 (vt i) = pk (112 * 32) 8 fun j => pk 112 32 fun k => x d k * vt i j := by
      intro d i
      rw [mul_comm, pk_mul]
      refine pk_congr fun j _ => ?_
      rw [mul_comm]; exact pk_mul _ _ _
    have e' : (fun j => kc j * pk 112 32 fun _ => 2 ^ 34) = fun j => pk 112 32 fun _ => 2 ^ 34 * kc j := by
      funext j; rw [mul_comm, pk_mul]
    show dg d0 * K0 + dg d1 * K1 + (dg d2 * K2 + Kc) = _
    rw [K0_eq, K1_eq, K2_eq, Kc_eq, e, e, e, e', pk_add, pk_add, pk_add, show (128 + 128 : ℕ) = 32 * 8 from rfl, ← pk_nest 32 8]
    refine pk_congr fun j _ => ?_
    rw [pk_add, pk_add, pk_add]
    refine pk_congr fun k hk => ?_
    rw [hg]; dsimp only
    rw [show (32 * j + k) / 32 = j by omega, show (32 * j + k) % 32 = k by omega]
  set g1 : ℕ → ℕ := fun i => max (g (128 + i)) (g i) with hg1
  set g2 : ℕ → ℕ := fun i => max (g1 (64 + i)) (g1 i) with hg2
  set g3 : ℕ → ℕ := fun i => max (g2 (32 + i)) (g2 i) with hg3
  have l1 : ∀ l < 128, g1 l < 2 ^ 59 := fun l hl => max_lt (g41 _ (by omega)) (g41 _ (by omega))
  have l2 : ∀ l < 64, g2 l < 2 ^ 59 := fun l hl => max_lt (l1 _ (by omega)) (l1 _ (by omega))
  have l3 : ∀ l < 32, g3 l < 2 ^ 59 := fun l hl => max_lt (l2 _ (by omega)) (l2 _ (by omega))
  have w : ∀ {a : ℕ}, a < 2 ^ 59 → a < 2 ^ 111 := fun h => h.trans (by norm_num)
  have dom : ∀ k < 32, ∀ j < 8, g (32 * j + k) ≤ g3 k := by
    intro k _ j hj
    simp only [hg3, hg2, hg1]
    interval_cases j
    · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (by rw [show 32 * 0 + k = k by omega])))
    · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right (by rw [show 32 * 1 + k = 32 + k by omega])))
    · exact le_max_of_le_right (le_max_of_le_left (le_max_of_le_right (by rw [show 32 * 2 + k = 64 + k by omega])))
    · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_right (by rw [show 32 * 3 + k = 64 + (32 + k) by omega])))
    · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (by rw [show 32 * 4 + k = 128 + k by omega])))
    · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_left (by rw [show 32 * 5 + k = 128 + (32 + k) by omega])))
    · exact le_max_of_le_right (le_max_of_le_left (le_max_of_le_left (by rw [show 32 * 6 + k = 128 + (64 + k) by omega])))
    · exact le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (by rw [show 32 * 7 + k = 128 + (64 + (32 + k)) by omega])))
  have es : supp (dg d0) (dg d1) (dg d2) = pk 112 4 fun v => ∑ s ∈ Finset.range 8, g3 (4 * s + v) := by
    unfold supp
    rw [eg, T128_eq, T64_eq, T32_eq]
    rw [show b128 = 112 * 128 from rfl, half_pk (m := 128) fun i hi => w (g41 i hi)]
    rw [show pk 112 128 (fun i => max (g (128 + i)) (g i)) = pk 112 (64 + 64) g1 from rfl, show b64 = 112 * 64 from rfl, half_pk (m := 64) fun i hi => w (l1 i hi)]
    rw [show pk 112 64 (fun i => max (g1 (64 + i)) (g1 i)) = pk 112 (32 + 32) g2 from rfl, show b32 = 112 * 32 from rfl, half_pk (m := 32) fun i hi => w (l2 i hi)]
    rw [show pk 112 32 (fun i => max (g2 (32 + i)) (g2 i)) = pk 112 (16 + 16) g3 from rfl, show b16 = 112 * 16 from rfl,
      hadd_pk (m := 16) fun i hi => (l3 i hi).trans (by norm_num)]
    rw [show (16 : ℕ) = 8 + 8 from rfl, show b8 = 112 * 8 from rfl, hadd_pk (m := 8) fun i hi => by
      have := l3 (8 + 8 + i) (by omega); have := l3 i (by omega); omega]
    rw [show pk 112 8 = pk 112 (4 + 4) from rfl, show b4 = 112 * 4 from rfl, hadd_pk (m := 4) fun i hi => by
      have := l3 (8 + 8 + (8 + i)) (by omega); have := l3 (8 + i) (by omega); have := l3 (8 + 8 + i) (by omega); have := l3 i (by omega); omega]
    refine pk_congr fun v _ => ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring_nf
  refine ⟨fun s v => (g3 (4 * s + v) : ℤ) - 6 * S.m * 2 ^ 34, ?_, ?_, ?_⟩
  · intro s hs v hv j hj
    have h := dom (4 * s + v) (by omega) j hj
    rw [hg] at h; dsimp only at h
    rw [show (32 * j + (4 * s + v)) / 32 = j by omega, show (32 * j + (4 * s + v)) % 32 = 4 * s + v by omega] at h
    have xc : ∀ d : ℕ → ℕ → ℤ, (∀ s < 8, ∀ v < 4, |d s v| < 2 ^ 34) → ((x d (4 * s + v) : ℕ) : ℤ) = d s v + 2 ^ 34 := by
      intro d h
      rw [hx]; dsimp only
      rw [show (4 * s + v) / 4 = s by omega, show (4 * s + v) % 4 = v by omega, dig_cast (h s hs v hv)]
    have hk : (kc j : ℤ) = 6 * S.m - (vt 0 j + vt 1 j + vt 2 j) := by
      have := vt_le' 0 j; have := vt_le' 1 j; have := vt_le' 2 j
      unfold kc; rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have h' : ((x d0 (4 * s + v) * vt 0 j + x d1 (4 * s + v) * vt 1 j + (x d2 (4 * s + v) * vt 2 j + 2 ^ 34 * kc j) : ℕ) : ℤ) ≤ g3 (4 * s + v) := by exact_mod_cast h
    push_cast at h'
    rw [xc d0 h0, xc d1 h1, xc d2 h2, hk] at h'
    linarith
  · intro v hv
    have a := fun s (hs : s < 8) => l3 (4 * s + v) (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    have := a 0; have := a 1; have := a 2; have := a 3; have := a 4; have := a 5; have := a 6; have := a 7
    have := S.size.2
    rw [abs_le]; constructor <;> omega
  · rw [natMul, natAdd, es, Nat.cast_mul, N1_cast, Nat.cast_add, pk_cast]
    have hh : ((hoff : ℕ) : ZMod M1) = -(48 * S.m * 2 ^ 34) * (1 + Bz (ZMod M1) + Bz (ZMod M1) ^ 2 + Bz (ZMod M1) ^ 3) := by
      unfold hoff; rw [Nat.cast_mul, N1_cast, Nat.cast_mul, Nat.cast_mul, one4_cast]; push_cast; ring
    rw [hh]
    unfold P4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    ring

end CompactSeptopert.Kernel

end
