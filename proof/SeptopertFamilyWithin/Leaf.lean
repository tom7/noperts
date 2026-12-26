module

public import MathlibSubset
public import SeptopertFamilyWithin.Sides
public import SeptopertFamilyWithin.Rays

/-!
# The test of a leaf

`SideNumbersOf` and `InsideSpeedsOf` say which polynomials are in the numbers that the program computes for a rule. If the test of the rays succeeds, then for
all solids of the box the velocities to the inside of all sides are at least `κ` times the size of the ray (`leafOK_spec`).
-/

@[expose] public section

namespace NearSept.Within
open NearSept.Cube MvPolynomial
open scoped Matrix

/-! ## The sides -/

/-- The factors of the six coordinates of the displacement. -/
def SideNumbers.displacement (S : SideNumbers) : Fin 6 → SignedNat := ![S.a, S.b, S.c, S.d, S.e, S.f]

theorem addDisplacement_spec {n : SignedVector} {S : SideNumbers} {k : SignedNat → SignedNat → SignedNat → SignedNat → SignedNat → SignedNat → Bool} :
    ∀ {c : ℕ}, addDisplacement n S c k = true →
    ∃ a b c' d e f, k a b c' d e f = true ∧ ∀ q, toInt (![a, b, c', d, e, f] q) = toInt (S.displacement q) + 2 ^ S.width * dotProduct (toIntVec n)
      (unitMove q c)
  | 0, h | 3, h | 6, h | _ + 7, h => ⟨_, _, _, _, _, _, h, fun q => by fin_cases q <;> simp [SideNumbers.displacement, unitMove]⟩
  | 1, h | 2, h | 4, h | 5, h => by
    simp only [addDisplacement, letSigned_eq] at h
    exact ⟨_, _, _, _, _, _, h, fun q => by fin_cases q <;> simp [SideNumbers.displacement, unitMove, toIntVec, toInt_add, toInt_shift, toInt_neg]⟩

/-- The bound `κ` for the terms of higher order at a side, as `sideNumbers` computes it. -/
def secondOrderBound (W : SignedVector) (M : SolidFamily) (x y z : ℕ) (S : List ℕ) (s : Side) : ℕ :=
  ((x.mul (sqrtUp (W.cross (SignedVector.sub (vertexAt (vertexList M) s.stop).center (vertexAt (vertexList M) s.start).center)).sq)).add
    (y.mul (S.getD s.point 0))).add z

/-- The numbers `R` are those of the sides `L`, with the bounds `κ`. -/
structure SideNumbersOf (M : SolidFamily) (w : Fin 3 → ℤ) (N : ℤ) (κ : Side → ℕ) (L : List Side) (R : SideNumbers) : Prop where
  width : R.width = 11264 * L.length
  displacement : ∀ q, toInt (R.displacement q) = packed (displacementTerm M w N q) L
  moment : toIntVec R.moment = fun i => packed (fun s => momentPoly M w s i) L
  normal : toIntVec R.normal = fun i => packed (fun s => scaledNormal M w s i) L
  bounds : (R.bounds : ℤ) = packed (fun s => C (κ s : ℤ) * (onePoly * (onePoly * onePoly))) L

theorem secondOrderBound_step (K k o t : ℕ) : ((K.add ((k.mul (o.mul (o.mul o))).shiftLeft t) : ℕ) : ℤ) = K + 2 ^ t * (k * (o * (o * o))) := by
  simp only [Nat.add_eq, Nat.mul_eq, Nat.shiftLeft_eq']; rw [Nat.shiftLeft_eq]; push_cast; ring

theorem sideNumbers_spec {M : SolidFamily} {w : Fin 3 → ℤ} {W : SignedVector} (hW : toIntVec W = w) {o : ℕ} (ho : (o : ℤ) = num onePoly) {N x y z : ℕ}
    {S : List ℕ} : ∀ {L : List Side} {k : SideNumbers → Bool}, (∀ s ∈ L, s.Ok) →
    sideNumbers W (vertexList M) ⟨N.mul (o.mul o), 0⟩ ⟨Nat.mul (2 ^ 27) o, 0⟩ (o.mul (o.mul o)) x y z S L k = true →
    ∃ R, k R = true ∧ (∀ s ∈ L, secondOrderBound W M x y z S s ≤ 2 ^ 80) ∧ SideNumbersOf M w N (secondOrderBound W M x y z S) L R
  | [], k, _, h => ⟨_, h, fun _ h => absurd h List.not_mem_nil, rfl, fun q => by fin_cases q <;> rfl, by funext i; fin_cases i <;> rfl,
      by funext i; fin_cases i <;> rfl, rfl⟩
  | s :: L, k, hL, h => by
    obtain ⟨hs, h2⟩ := List.forall_mem_cons.mp hL
    obtain ⟨R, h, hκ, H⟩ := sideNumbers_spec hW ho h2 h
    simp only [letNat_eq, letVector_eq, Bool.and_eq_true] at h
    obtain ⟨h1, h⟩ := h
    obtain ⟨a, b, c, d, e, f, h, hd⟩ := addDisplacement_spec h
    have hn := toIntVec_normal (M := M) hW hs
    have hc := (vertexAt_vertexList M (fin7 s.point)).2
    rw [fin7_val hs.1] at hc
    refine ⟨_, h, List.forall_mem_cons.mpr ⟨Nat.le_of_ble_eq_true h1, hκ⟩, ?_, fun q => ?_, ?_, ?_, ?_⟩
    · change R.width + 11264 = _
      rw [H.width, List.length_cons]; ring
    · refine (hd q).trans ?_
      rw [packed, H.displacement, H.width, toIntVec_smul, hn, displacementTerm, map_dotProduct]
      congr 3
      · funext i
        rw [Pi.smul_apply, smul_eq_mul, map_mul, map_mul, map_mul, num_C, ← ho, toInt_nat]
        push_cast [Nat.mul_eq]; ring
      · funext i; exact (num_C _).symm
    · rw [toIntVec_add, toIntVec_shift, toIntVec_cross, hn, hc, H.moment, H.width]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, packed, momentPoly]
      rw [← map_crossProduct]
    · rw [toIntVec_add, toIntVec_shift, toIntVec_smul, hn, H.normal, H.width]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, packed, scaledNormal, map_mul, num_C]
      rw [← ho, toInt_nat]
      push_cast [Nat.mul_eq]; ring
    · refine (secondOrderBound_step _ _ _ _).trans ?_
      rw [packed, map_mul, map_mul, map_mul, num_C, ← ho, ← H.bounds, H.width]; rfl

/-! ## The velocities -/

/-- The six numbers for the coordinates of the displacement. -/
def InsideSpeeds.coord (R : InsideSpeeds) : Fin 6 → ℕ := ![R.a, R.b, R.c, R.d, R.e, R.f]

/-- The numbers `R` are those of the map `m` for the sides `L`, with the bounds `κ`. -/
structure InsideSpeedsOf (M : SolidFamily) (w : Fin 3 → ℤ) (N : ℤ) (m : Fin 6 → Motion) (κ : Side → ℕ) (L : List Side) (R : InsideSpeeds) : Prop where
  signs : R.signs = signBits L.length
  bounds : (R.bounds : ℤ) = packed (fun s => C (κ s : ℤ) * (onePoly * (onePoly * onePoly))) L
  coord : ∀ q, (R.coord q : ℤ) = R.shift + packed (insideSpeedPoly M w N m q) L
  total : R.total = (R.a + R.b + R.c + R.d + R.e + R.f + R.shift) * 2 ^ 60

theorem packed_dot {α : Type} (u : Fin 3 → Poly) (v : α → Fin 3 → Poly) (L : List α) :
    dotProduct (fun i => num (u i)) (fun i => packed (fun s => v s i) L) = packed (fun s => dotProduct u (v s)) L := by
  simp only [Matrix.vec3_dotProduct, packed_add, packed_mul]

theorem packed_insideSpeedPoly (M : SolidFamily) (w : Fin 3 → ℤ) (N : ℤ) (m : Fin 6 → Motion) (q : Fin 6) (L : List Side) :
    packed (insideSpeedPoly M w N m q) L = packed (displacementTerm M w N q) L +
    dotProduct (fun i => num (rotationPoly m q i)) (fun i => packed (fun s => momentPoly M w s i) L) + dotProduct (fun i => num (velocityPoly m q i))
      (fun i => packed (fun s => scaledNormal M w s i) L) := by
  rw [packed_dot, packed_dot, ← packed_add, ← packed_add]; rfl

theorem insideSpeed_spec {g : ℕ} {S : SideNumbers} {d : SignedNat} {m : Motion} {k : ℕ → Bool} (h : insideSpeed basis g S d m k = true) :
    ∃ r : ℕ, k r = true ∧ (r : ℤ) = g + (toInt d + dotProduct (fun i => num (![m.x.poly, m.y.poly, m.z.poly] i)) (toIntVec S.moment) +
      dotProduct (fun i => num (![m.u.poly, m.v.poly, m.w.poly] i)) (toIntVec S.normal)) := by
  simp only [insideSpeed, letVector_eq, letSigned_eq, letNat_eq, Bool.and_eq_true] at h
  refine ⟨_, h.2, ?_⟩
  have h1 := Nat.le_of_ble_eq_true h.1
  have e : ∀ a b c : Affine, toIntVec ⟨a.num basis, b.num basis, c.num basis⟩ = fun i => num (![a.poly, b.poly, c.poly] i) := fun a b c => by
    funext i; fin_cases i <;> simp [toIntVec, toInt_num]
  rw [← e, ← e, ← toInt_dot, ← toInt_dot, ← toInt_add, ← toInt_add, toInt]
  simp only [Nat.sub_eq, Nat.add_eq] at h1 ⊢
  push_cast [h1]; ring

theorem insideSpeeds_spec {M : SolidFamily} {w : Fin 3 → ℤ} {N : ℤ} {κ : Side → ℕ} {L : List Side} {S : SideNumbers} (H : SideNumbersOf M w N κ L S)
    {k : InsideSpeeds → Bool} {m : Fin 6 → Motion}
    (h : insideSpeeds basis (signBits L.length) S [m 0, m 1, m 2, m 3, m 4, m 5] k = true) : ∃ R, k R = true ∧ InsideSpeedsOf M w N m κ L R := by
  simp only [insideSpeeds, letNat_eq] at h
  obtain ⟨a, h, ha⟩ := insideSpeed_spec h
  obtain ⟨b, h, hb⟩ := insideSpeed_spec h
  obtain ⟨c, h, hc⟩ := insideSpeed_spec h
  obtain ⟨d, h, hd⟩ := insideSpeed_spec h
  obtain ⟨e, h, he⟩ := insideSpeed_spec h
  obtain ⟨f, h, hf⟩ := insideSpeed_spec h
  refine ⟨_, h, rfl, H.bounds, fun q => ?_, rfl⟩
  rw [packed_insideSpeedPoly, ← H.moment, ← H.normal, ← H.displacement]
  fin_cases q
  exacts [ha, hb, hc, hd, he, hf]

/-! ## The rays -/

section
variable {M : SolidFamily} {w : Fin 3 → ℤ} {N : ℤ} {m : Fin 6 → Motion} {κ : Side → ℕ} {L : List Side} (hM : VerticesOK M) (hw : ∀ i, |w i| ≤ 2 ^ 14)
    (hN : |N| ≤ 2 ^ 42)
  (hm : ∀ q, (m q).Small) (hκ : ∀ s ∈ L, κ s ≤ 2 ^ 80) {R : InsideSpeeds} (H : InsideSpeedsOf M w N m κ L R)
include hM hw hN hm hκ H

/-- **The test of the rays.** -/
theorem leafOK_spec {K : List Int6} : ∀ {l : List Ray}, (∀ r ∈ l, GoodRay K r) → leafOK R l = true → ∀ r ∈ l, ∀ s ∈ L, ∀ t : Fin 3 → ℝ, (∀ i, |t i| ≤ 1) →
    (κ s : ℝ) * r.size ≤ ∑ q : Fin 6, (coord r q : ℝ) * value t (insideSpeedPoly M w N m q s)
  | [], _, _ => fun _ h => absurd h List.not_mem_nil
  | r :: l, hG, h => by
    obtain ⟨g1, g2⟩ := List.forall_mem_cons.mp hG
    simp only [leafOK, letNat_eq, Bool.and_eq_true] at h
    obtain ⟨a0, ⟨a1, a2⟩, a3⟩ := h
    refine List.forall_mem_cons.mpr ⟨fun s hs t ht => ?_, leafOK_spec g2 a3⟩
    have c0 : (r.size : ℤ) ≤ 2 ^ 68 := by exact_mod_cast Nat.le_of_ble_eq_true a0
    have c1 : ∑ q : Fin 6, |coord r q| ≤ r.size := (Fin.sum_univ_six _).trans_le g1.size
    have bd : ∀ s ∈ L, Bounded 3 (2 ^ 175 - 1) (∑ q : Fin 6, C (coord r q) * insideSpeedPoly M w N m q s + C (-(r.size : ℤ)) *
      (C (κ s : ℤ) * (onePoly * (onePoly * onePoly)))) := fun s hs => by
      have b1 := Bounded.sum (s := Finset.univ) fun (q : Fin 6) _ => (bounded_insideSpeedPoly hM hw hN hm q s).smul (coord r q)
      have b2 := ((bounded_one.mul (bounded_one.mul bounded_one)).smul (κ s : ℤ)).smul (-(r.size : ℤ))
      refine (b1.add b2).mono ?_
      have k1 : (κ s : ℤ) ≤ 2 ^ 80 := by exact_mod_cast hκ s hs
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg _), abs_of_nonneg (Int.natCast_nonneg _)]
      have := mul_le_mul c0 (mul_le_mul_of_nonneg_right k1 (show (0 : ℤ) ≤ 8 * (8 * 8) by norm_num)) (by positivity) (by norm_num)
      have h1 := mul_le_mul_of_nonneg_right (c1.trans c0) (show (0 : ℤ) ≤ 2 ^ 106 by norm_num)
      rw [← Finset.sum_mul]
      norm_num at this h1 ⊢
      linarith
    have key := packed_nonneg (by norm_num) (by norm_num) bd (V := _) ?_ (H.signs ▸ Nat.eq_of_beq_eq_true a2) ht s hs
    · simp only [map_add, map_sum, map_mul, value_C, value_one] at key
      push_cast at key
      linarith
    · have hd : ∀ i, (rayDigit r.num i : ℤ) = coord r i + 2 ^ 60 := fun i => by simp [coord]
      have a4 := Nat.le_of_ble_eq_true a1
      have es := g1.sum
      have e0 := H.coord 0; have e1 := H.coord 1; have e2 := H.coord 2; have e3 := H.coord 3; have e4 := H.coord 4; have e5 := H.coord 5
      simp only [InsideSpeeds.coord] at e0 e1 e2 e3 e4 e5
      simp at e0 e1 e2 e3 e4 e5
      have ps : ∀ s, ∑ q : Fin 6, C (coord r q) * insideSpeedPoly M w N m q s = C (coord r 0) * insideSpeedPoly M w N m 0 s + C (coord r 1) *
        insideSpeedPoly M w N m 1 s +
        C (coord r 2) * insideSpeedPoly M w N m 2 s + C (coord r 3) * insideSpeedPoly M w N m 3 s + C (coord r 4) * insideSpeedPoly M w N m 4 s + C
          (coord r 5) * insideSpeedPoly M w N m 5 s := fun s => Fin.sum_univ_six _
      simp only [ps, packed_add, packed_mul, num_C, ← H.bounds]
      rw [H.total] at a4 ⊢
      simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq] at a4 ⊢
      rw [Nat.cast_sub a4]
      push_cast [hd, e0, e1, e2, e3, e4, e5]
      linear_combination (R.shift : ℤ) * es
end

end NearSept.Within
