module

public import CompactSeptopert.LeafGood
public import CompactSeptopert.Nbhd

@[expose] public section

/-!
# The checker is correct

* `loc` is the test that a box lies in the neighbourhood `k` of a special view; `loc_sound`.
* `run_sound`: if `run` accepts a certificate, all poses of the box are good, and the rest of the digits is accepted by the continuation.
* `allGood_of_roots`: twelve boxes cover the whole domain.
-/

namespace CompactSeptopert

open scoped Matrix
open Kernel Finset

set_option exponentiation.threshold 100000

/-! ### The local test -/

/-- An integer modulo `M1`. -/
def zn (x : ℤ) : ℕ := match x with | .ofNat n => n | .negSucc n => Nat.mul N1 (Nat.succ n)

/-- `0 ≤ A + B p + C q` at the four corner views. -/
def viewRow (P Q : ℕ) (x : ℤ × ℤ × ℤ) : Bool :=
  Nat.beq T4 (Nat.land (Nat.mod (Nat.add (Nat.add (Nat.mul (zn x.1) E4) (Nat.add (Nat.mul (zn x.2.1) P) (Nat.mul (zn x.2.2) Q))) T4) M1) T4)

/-- `|A₀ + A₁ a + A₂ b| r ≤ B` at a corner. -/
def rotCorner (c0 c1 c2 B : ℤ) (a b r : ℕ) : Bool :=
  Nat.ble (Nat.mul (Int.natAbs (c0 * 16384 + c1 * ((a : ℤ) - 16384) + c2 * ((b : ℤ) - 16384))) r) (Nat.mul (Int.toNat B) SS)

def rotRow1 (a0 a1 b0 b1 r1 : ℕ) (c0 c1 c2 B : ℤ) : Bool :=
  rotCorner c0 c1 c2 B a0 b0 r1 && rotCorner c0 c1 c2 B a0 b1 r1 && rotCorner c0 c1 c2 B a1 b0 r1 && rotCorner c0 c1 c2 B a1 b1 r1

/-- A row of `rotRows` for the box; the coordinates are shifted by `f`. -/
def rotRow (f : Fin 3) (a0 a1 b0 b1 r1 : ℕ) (x : ℤ × ℤ × ℤ × ℤ) : Bool :=
  match f with
  | 0 => rotRow1 a0 a1 b0 b1 r1 x.1 x.2.1 x.2.2.1 x.2.2.2
  | 1 => rotRow1 a0 a1 b0 b1 r1 x.2.1 x.2.2.1 x.1 x.2.2.2
  | 2 => rotRow1 a0 a1 b0 b1 r1 x.2.2.1 x.1 x.2.1 x.2.2.2

def locK (f : Fin 3) (k : Fin 5) (p0 p1 q0 q1 a0 a1 b0 b1 r1 : ℕ) : Bool :=
  (rotRows k).all (rotRow f a0 a1 b0 b1 r1) && views p0 p1 q0 q1 (fun P Q _ => (viewRows k).all (viewRow P Q))

/-- The test for the boxes in the neighbourhood of a special view. -/
def loc (f : Fin 3) (kind : ℕ) : ℕ → BoxFn := fun k p0 p1 q0 q1 a0 a1 b0 b1 _ r1 =>
  match kind with
  | 0 =>
    match k with
    | 0 => locK f 0 p0 p1 q0 q1 a0 a1 b0 b1 r1
    | 1 => locK f 1 p0 p1 q0 q1 a0 a1 b0 b1 r1
    | 2 => locK f 2 p0 p1 q0 q1 a0 a1 b0 b1 r1
    | 3 => locK f 3 p0 p1 q0 q1 a0 a1 b0 b1 r1
    | 4 => locK f 4 p0 p1 q0 q1 a0 a1 b0 b1 r1
    | _ => false
  | _ => false

theorem zn_cast (x : ℤ) : ((zn x : ℕ) : ZMod M1) = (x : ZMod M1) := by
  cases x with
  | ofNat n => simp [zn]
  | negSucc n =>
    show ((N1 * (n + 1) : ℕ) : ZMod M1) = _
    rw [Nat.cast_mul, N1_cast, Int.cast_negSucc]; push_cast; ring

theorem viewRow_spec {P Q : ℕ} {pv qv : ℕ → ℤ} (hP : (P : ZMod M1) = P4 pv) (hQ : (Q : ZMod M1) = P4 qv) (bp : ∀ v < 4, |pv v| ≤ 16384) (bq : ∀ v < 4, |qv v| ≤ 16384)
    {x : ℤ × ℤ × ℤ} (b0 : |x.1| ≤ 2 ^ 20) (b1 : |x.2.1| ≤ 2 ^ 20) (b2 : |x.2.2| ≤ 2 ^ 20) (h : viewRow P Q x = true) :
    ∀ v < 4, 0 ≤ x.1 * 16384 + x.2.1 * pv v + x.2.2 * qv v := by
  have hT : T4 = pk 112 4 fun _ => 2 ^ 111 := by unfold T4 one4 X1 X2 X3 L; decide +kernel
  have bd : ∀ v < 4, |x.1 * 16384 + x.2.1 * pv v + x.2.2 * qv v| < 2 ^ 40 := by
    intro v hv
    have a := abs_le.mp b0; have c := abs_le.mp (abs_mul_le b1 (bp v hv)); have e := abs_le.mp (abs_mul_le b2 (bq v hv))
    rw [abs_lt]; constructor <;> linarith [a.1, a.2, c.1, c.2, e.1, e.2]
  have hd : (zn x.1 * E4 + (zn x.2.1 * P + zn x.2.2 * Q) + T4) % M1 = pk 112 4 fun v => (x.1 * 16384 + x.2.1 * pv v + x.2.2 * qv v + (2 ^ 111 : ℕ)).toNat := by
    refine mod_digits (by norm_num) (fun v => x.1 * 16384 + x.2.1 * pv v + x.2.2 * qv v) (2 ^ 111) (fun v hv => ?_) ?_
    · have := abs_lt.mp (bd v hv); push_cast; constructor <;> linarith [this.1, this.2]
    · have hT' : ((T4 : ℕ) : ZMod M1) = 2 ^ 111 * (1 + Bz (ZMod M1) + Bz (ZMod M1) ^ 2 + Bz (ZMod M1) ^ 3) := by
        unfold T4; rw [Nat.cast_mul, one4_cast]; push_cast; norm_num
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, zn_cast, zn_cast, zn_cast, hP, hQ, hT', E4_cast]
      unfold P4; simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      push_cast
      norm_num
      ring
  have hb := (Nat.eq_of_beq_eq_true h).symm
  rw [show Nat.mod (Nat.add (Nat.add (Nat.mul (zn x.1) E4) (Nat.add (Nat.mul (zn x.2.1) P) (Nat.mul (zn x.2.2) Q))) T4) M1 =
    (zn x.1 * E4 + (zn x.2.1 * P + zn x.2.2 * Q) + T4) % M1 from rfl, hd, hT] at hb
  intro v hv
  have := top_digits (n := 4) (fun v hv => by have := abs_lt.mp (bd v hv); push_cast; omega) hb v hv
  have := abs_lt.mp (bd v hv)
  push_cast at *
  omega

/-- A linear function on a rectangle is at most a bound that holds at the corners. -/
theorem lin_le {c0 c1 c2 a₀ a₁ b₀ b₁ a b K : ℝ} (ha : a₀ ≤ a) (ha' : a ≤ a₁) (hb : b₀ ≤ b) (hb' : b ≤ b₁) (h00 : c0 + c1 * a₀ + c2 * b₀ ≤ K) (h01 : c0 + c1 * a₀ + c2 * b₁ ≤ K)
    (h10 : c0 + c1 * a₁ + c2 * b₀ ≤ K) (h11 : c0 + c1 * a₁ + c2 * b₁ ≤ K) : c0 + c1 * a + c2 * b ≤ K := by
  rcases le_total 0 c1 with h1 | h1 <;> rcases le_total 0 c2 with h2 | h2
  · linarith [mul_le_mul_of_nonneg_left ha' h1, mul_le_mul_of_nonneg_left hb' h2]
  · linarith [mul_le_mul_of_nonneg_left ha' h1, mul_le_mul_of_nonpos_left hb h2]
  · linarith [mul_le_mul_of_nonpos_left ha h1, mul_le_mul_of_nonneg_left hb' h2]
  · linarith [mul_le_mul_of_nonpos_left ha h1, mul_le_mul_of_nonpos_left hb h2]

theorem rotRow1_spec {a0 a1 b0 b1 r1 : ℕ} {c0 c1 c2 B : ℤ} (hB : 0 ≤ B) (h : rotRow1 a0 a1 b0 b1 r1 c0 c1 c2 B = true) {a b r : ℝ}
    (ha : (a0 : ℝ) ≤ 16384 * (a + 1)) (ha' : 16384 * (a + 1) ≤ a1) (hb : (b0 : ℝ) ≤ 16384 * (b + 1)) (hb' : 16384 * (b + 1) ≤ b1) (hr : 0 ≤ r) (hr' : 16384 * r ≤ r1) :
    |((c0 : ℝ) + c1 * a + c2 * b) * r| ≤ B := by
  have co : ∀ {x y : ℕ}, rotCorner c0 c1 c2 B x y r1 = true → |(c0 : ℝ) * 16384 + c1 * (x - 16384) + c2 * (y - 16384)| * r1 ≤ B * 268435456 := by
    intro x y h
    have h1 : (c0 * 16384 + c1 * ((x : ℤ) - 16384) + c2 * ((y : ℤ) - 16384)).natAbs * r1 ≤ B.toNat * 268435456 := Nat.le_of_ble_eq_true h
    have h2 : (((c0 * 16384 + c1 * ((x : ℤ) - 16384) + c2 * ((y : ℤ) - 16384)).natAbs * r1 : ℕ) : ℤ) ≤ ((B.toNat * 268435456 : ℕ) : ℤ) := by exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_mul, Int.natCast_natAbs, Int.toNat_of_nonneg hB] at h2
    exact_mod_cast h2
  unfold rotRow1 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩ := h
  have h00 := co h00; have h01 := co h01; have h10 := co h10; have h11 := co h11
  have r1' : (0 : ℝ) ≤ r1 := Nat.cast_nonneg _
  have sp : ∀ {x : ℝ}, |x| * r1 ≤ B * 268435456 → x * r1 ≤ B * 268435456 ∧ (-x) * r1 ≤ B * 268435456 := fun {x} h =>
    ⟨(mul_le_mul_of_nonneg_right (le_abs_self x) r1').trans h, (mul_le_mul_of_nonneg_right (neg_le_abs x) r1').trans h⟩
  have u := lin_le (c0 := c0 * 16384 * r1) (c1 := c1 * r1) (c2 := c2 * r1) (K := B * 268435456) (a := 16384 * a) (b := 16384 * b) (a₀ := (a0 : ℝ) - 16384) (a₁ := (a1 : ℝ) - 16384)
    (b₀ := (b0 : ℝ) - 16384) (b₁ := (b1 : ℝ) - 16384) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [(sp h00).1]) (by linarith [(sp h01).1])
    (by linarith [(sp h10).1]) (by linarith [(sp h11).1])
  have l := lin_le (c0 := -(c0 * 16384 * r1)) (c1 := -(c1 * r1)) (c2 := -(c2 * r1)) (K := B * 268435456) (a := 16384 * a) (b := 16384 * b) (a₀ := (a0 : ℝ) - 16384) (a₁ := (a1 : ℝ) - 16384)
    (b₀ := (b0 : ℝ) - 16384) (b₁ := (b1 : ℝ) - 16384) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [(sp h00).2]) (by linarith [(sp h01).2])
    (by linarith [(sp h10).2]) (by linarith [(sp h11).2])
  have m : |(c0 : ℝ) + c1 * a + c2 * b| * r1 ≤ B * 16384 := by
    rcases abs_cases ((c0 : ℝ) + c1 * a + c2 * b) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  rw [abs_mul, abs_of_nonneg hr]
  have := mul_le_mul_of_nonneg_left hr' (abs_nonneg ((c0 : ℝ) + c1 * a + c2 * b))
  linarith

theorem rows_ok : (∀ k, ∀ x ∈ viewRows k, |x.1| ≤ 2 ^ 20 ∧ |x.2.1| ≤ 2 ^ 20 ∧ |x.2.2| ≤ 2 ^ 20) ∧ ∀ k, ∀ x ∈ rotRows k, 0 ≤ x.2.2.2 := by
  constructor <;> decide

theorem locK_sound {f : Fin 3} {k : Fin 5} {neg : Bool} {p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 : ℕ} (H : LocalOK k) (d : Dom p0 p1 q0 q1 a0 a1 b0 b1 r0 r1)
    (h : locK f k p0 p1 q0 q1 a0 a1 b0 b1 r1 = true) : BoxGood f 0 neg p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 := by
  intro p q a b r hb hpq hc
  have hp1 : 16384 * (p + 1) ≤ p1 := by rcases hb.p1 with h | h; exacts [h.le, h.2]
  have b1 : (p1 : ℝ) ≤ 32768 := by exact_mod_cast d.p1
  have b2 : (0 : ℝ) ≤ q0 := Nat.cast_nonneg _
  unfold locK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr, hv⟩ := h
  obtain ⟨pv, qv, P, Q, R, hv, hH, hP, hQ, _⟩ := views_spec d.p d.p1 d.q d.q1 hv
  refine H p q _ (by linarith [hb.q0]) hpq (by linarith) hc ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨w, hw, h1, hp, hq⟩ := hH.hull (16384 * p) (16384 * q) (by linarith [hb.p0]) (by linarith) (by linarith [hb.q0]) (by linarith [hb.q1]) (by linarith)
    obtain ⟨c0, c1, c2⟩ := rows_ok.1 k x hx
    have g := viewRow_spec hP hQ hH.bp hH.bq c0 c1 c2 (List.all_eq_true.mp hv x hx)
    have s : 0 ≤ ∑ v ∈ range 4, w v * ((x.1 : ℝ) * 16384 + x.2.1 * pv v + x.2.2 * qv v) :=
      sum_nonneg fun v hv => mul_nonneg (hw v) (by exact_mod_cast g v (mem_range.mp hv))
    have e : ∑ v ∈ range 4, w v * ((x.1 : ℝ) * 16384 + x.2.1 * pv v + x.2.2 * qv v) =
        x.1 * 16384 * ∑ v ∈ range 4, w v + x.2.1 * ∑ v ∈ range 4, w v * pv v + x.2.2 * ∑ v ∈ range 4, w v * qv v := by
      simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
    rw [e, h1, hp, hq] at s
    linarith
  · have h := List.all_eq_true.mp hr x hx
    have r0' : (0 : ℝ) ≤ r0 := Nat.cast_nonneg _
    have g := fun {c0 c1 c2 : ℤ} (h : rotRow1 a0 a1 b0 _ r1 c0 c1 c2 x.2.2.2 = true) =>
      rotRow1_spec (rows_ok.2 k x hx) h hb.a0 hb.a1 hb.b0 hb.b1 (by linarith [hb.r0] : 0 ≤ r) hb.r1
    have sgn : ∀ y : ℝ, |(sg neg : ℝ) * y| = |y| := fun y => by cases neg <;> simp [sg]
    unfold rotRow at h
    split at h <;> refine le_of_eq_of_le ?_ (g h) <;> rw [← sgn (_ * r)] <;> congr 1 <;> simp [ev, rQ] <;> ring

theorem loc_sound {f : Fin 3} {kind : ℕ} {neg : Bool} (H : ∀ k, LocalOK k) (i p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 : ℕ) (d : Dom p0 p1 q0 q1 a0 a1 b0 b1 r0 r1)
    (h : loc f kind i p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 = true) : BoxGood f kind neg p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 := by
  unfold loc at h
  split at h
  · split at h
    · exact locK_sound (H 0) d h
    · exact locK_sound (H 1) d h
    · exact locK_sound (H 2) d h
    · exact locK_sound (H 3) d h
    · exact locK_sound (H 4) d h
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ### The tree -/

theorem mid_le {x y : ℕ} (h : x ≤ y) : x ≤ mid x y ∧ mid x y ≤ y := by
  have : mid x y = (x + y) / 2 := Nat.shiftRight_one _
  omega

section
variable {sp : ℕ → BoxFn} {f : Fin 3} {kind : ℕ} {neg : Bool}

/-- What `run` proves. -/
def RunOK (f : Fin 3) (kind : ℕ) (neg : Bool) (rec : ℕ → (ℕ → Bool) → BoxFn) : Prop :=
  ∀ D k p0 p1 q0 q1 a0 a1 b0 b1 r0 r1, Dom p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 → rec D k p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 = true →
    (∃ D', k D' = true) ∧ BoxGood f kind neg p0 p1 q0 q1 a0 a1 b0 b1 r0 r1

theorem node_sound (hk : kind < 2) (hsp : ∀ i p0 p1 q0 q1 a0 a1 b0 b1 r0 r1, Dom p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 → sp i p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 = true →
    BoxGood f kind neg p0 p1 q0 q1 a0 a1 b0 b1 r0 r1) {rec : ℕ → (ℕ → Bool) → BoxFn} (ih : RunOK f kind neg rec) : RunOK f kind neg (node sp f kind neg rec) := by
  intro D k p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 d h
  unfold node at h
  split at h
  · have m := mid_le d.p
    obtain ⟨⟨D', h2⟩, g1⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with p := m.1, p1 := m.2.trans d.p1 } h
    obtain ⟨hk', g2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with p := m.2 } h2
    refine ⟨hk', fun p q a b r hb => ?_⟩
    rcases lt_or_ge (16384 * (p + 1)) (mid p0 p1 : ℕ) with hl | hl
    · exact g1 p q a b r { hb with p1 := Or.inl hl }
    · exact g2 p q a b r { hb with p0 := hl }
  · have m := mid_le d.q
    obtain ⟨⟨D', h2⟩, g1⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with q := m.1, q1 := m.2.trans d.q1 } h
    obtain ⟨hk', g2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with q := m.2 } h2
    refine ⟨hk', fun p q a b r hb => ?_⟩
    rcases le_total (16384 * (q + 1)) (mid q0 q1 : ℕ) with hl | hl
    · exact g1 p q a b r { hb with q1 := hl }
    · exact g2 p q a b r { hb with q0 := hl }
  · have m := mid_le d.a
    obtain ⟨⟨D', h2⟩, g1⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with a := m.1, a1 := m.2.trans d.a1 } h
    obtain ⟨hk', g2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with a := m.2 } h2
    refine ⟨hk', fun p q a b r hb => ?_⟩
    rcases le_total (16384 * (a + 1)) (mid a0 a1 : ℕ) with hl | hl
    · exact g1 p q a b r { hb with a1 := hl }
    · exact g2 p q a b r { hb with a0 := hl }
  · have m := mid_le d.b
    obtain ⟨⟨D', h2⟩, g1⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with b := m.1, b1 := m.2.trans d.b1 } h
    obtain ⟨hk', g2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with b := m.2 } h2
    refine ⟨hk', fun p q a b r hb => ?_⟩
    rcases le_total (16384 * (b + 1)) (mid b0 b1 : ℕ) with hl | hl
    · exact g1 p q a b r { hb with b1 := hl }
    · exact g2 p q a b r { hb with b0 := hl }
  · have m := mid_le d.r
    obtain ⟨⟨D', h2⟩, g1⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with r := m.1, r1 := m.2.trans d.r1 } h
    obtain ⟨hk', g2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ { d with r := m.2 } h2
    refine ⟨hk', fun p q a b r hb => ?_⟩
    rcases le_total (16384 * r) (mid r0 r1 : ℕ) with hl | hl
    · exact g1 p q a b r { hb with r1 := hl }
    · exact g2 p q a b r { hb with r0 := hl }
  · obtain ⟨h1, pv, qv, hH, h2⟩ := leafA_spec f.2 hk d h
    exact ⟨h1, boxGood_of_leafOK hk hH d h2⟩
  · obtain ⟨h1, pv, qv, hH, h2⟩ := leafB_spec f.2 hk d h
    exact ⟨h1, boxGood_of_leafOK hk hH d h2⟩
  · split at h
    · obtain ⟨h1, pv, qv, hH, h2⟩ := leafC_spec f.2 hk d h
      exact ⟨h1, boxGood_of_outOK hk hH d h2⟩
    · -- `p ≤ q`
      simp only [Bool.and_eq_true] at h
      refine ⟨⟨_, h.2⟩, fun p q a b r hb hpq => ?_⟩
      exfalso
      have e1 : (p1 : ℝ) ≤ q0 := by exact_mod_cast Nat.le_of_ble_eq_true h.1.1
      have e2 : q0 + 1 ≤ 32768 := Nat.le_of_ble_eq_true h.1.2
      have e3 := Nat.le_of_ble_eq_true h.1.1
      rcases hb.p1 with hl | ⟨hl, _⟩
      · linarith [hb.q0]
      · omega
    · rw [Bool.and_eq_true] at h
      exact ⟨⟨_, h.2⟩, hsp _ _ _ _ _ _ _ _ _ _ _ d h.1⟩

/-- **The tree.** -/
theorem run_sound (hk : kind < 2) (hsp : ∀ i p0 p1 q0 q1 a0 a1 b0 b1 r0 r1, Dom p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 → sp i p0 p1 q0 q1 a0 a1 b0 b1 r0 r1 = true →
    BoxGood f kind neg p0 p1 q0 q1 a0 a1 b0 b1 r0 r1) : ∀ fuel, RunOK f kind neg (run sp f kind neg fuel)
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h (by simp [run])
  | n + 1 => node_sound hk hsp (run_sound hk hsp n)
end

/-! ### The whole domain -/

/-- The test of a whole root box. -/
def check (f : Fin 3) (kind : ℕ) (neg : Bool) (fuel D : ℕ) : Bool :=
  run (loc f kind) f kind neg fuel D (fun D => Nat.beq D 0) 0 32768 0 32768 0 32768 0 32768 0 16384

/-- The claim for a root box. -/
def RootGood (f : Fin 3) (kind : ℕ) (neg : Bool) : Prop := BoxGood f kind neg 0 32768 0 32768 0 32768 0 32768 0 16384

theorem check_sound {f : Fin 3} {kind : ℕ} {neg : Bool} {fuel D : ℕ} (hk : kind < 2) (H : ∀ k, LocalOK k) (h : check f kind neg fuel D = true) : RootGood f kind neg :=
  (run_sound hk (loc_sound H) fuel _ _ _ _ _ _ _ _ _ _ _ _ (by constructor <;> norm_num) h).2

theorem Cell.neg {n : Fin 3 → ℝ} {q₀ : ℝ} {u : Fin 3 → ℝ} (h : Cell n q₀ u) : Cell n (-q₀) (-u) := by
  refine ⟨?_, fun i => ?_⟩
  · have := h.sum; rw [abs_neg]; refine le_of_eq_of_le ?_ this; rw [← abs_neg]; congr 1; simp; ring
  · have := h.mirror i; rw [neg_dotProduct]; refine le_of_eq_of_le ?_ (this.trans_eq ?_) <;> ring

/-- **The twelve root boxes cover the domain.** -/
theorem allGood_of_roots (H : ∀ f, ∀ kind < 2, ∀ neg, RootGood f kind neg) : AllGood := by
  intro p q hq hqp hp f a b t s ha hb hts hc
  have ha := abs_le.mp ha
  have hb := abs_le.mp hb
  have mk : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → InBox 0 32768 0 32768 0 32768 0 32768 0 16384 p q a b r := fun r h0 h1 => by
    constructor <;> push_cast <;> first | linarith | exact Or.inr ⟨trivial, by linarith⟩
  rcases hts with ⟨rfl, hs⟩ | ⟨rfl, ht⟩
  · rcases le_total 0 s with h0 | h0
    · have := H f 0 (by norm_num) false p q a b s (mk s h0 ((le_abs_self s).trans hs)) hqp
      simp only [sg, tQ, rQ, ite_true, Int.cast_one, one_mul, Bool.false_eq_true, ite_false] at this
      exact this hc
    · have := H f 0 (by norm_num) true p q a b (-s) (mk (-s) (by linarith) ((neg_le_abs s).trans hs)) hqp
      simp only [sg, tQ, rQ, ite_true, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg] at this
      exact this hc
  · rcases le_total 0 t with h0 | h0
    · have := H f 1 (by norm_num) false p q a b t (mk t h0 ((le_abs_self t).trans ht)) hqp
      simp only [sg, tQ, rQ, one_ne_zero, ite_false, Int.cast_one, one_mul, Bool.false_eq_true] at this
      exact this hc
    · have := H f 1 (by norm_num) true p q a b (-t) (mk (-t) (by linarith) ((neg_le_abs t).trans ht)) hqp
      simp only [sg, tQ, rQ, ite_true, one_ne_zero, ite_false, Int.cast_neg, Int.cast_one, mul_one, neg_smul] at this
      refine good_of_scale (c := 1) (k := -1) one_ne_zero (by norm_num) ?_
      rw [one_smul, neg_one_mul, neg_one_smul]
      exact this hc.neg

end CompactSeptopert

end
