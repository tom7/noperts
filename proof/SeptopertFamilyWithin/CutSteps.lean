module

public import MathlibSubset
public import SeptopertFamilyWithin.Rays

/-!
# The steps of a cut

`cutCone` consists of small programs that give their result to the rest of the program. For each of them there is a theorem that says what the result is. The
last section is about the numbers from which `noRayInFace` and `newRays` read which rays lie in a face.
-/

@[expose] public section

namespace NearSept.Within
open DoubleDescription NearSept.Cube

-- for `2 ^ 1344`
set_option exponentiation.threshold 2000

/-! ## Sorting -/

/-- The value of a form on a ray, as `sortRays` computes it from the numbers `a` and `y` of the form. -/
def formValue (a y : ℕ) (r : Ray) : ℤ := (((r.num * a) >>> 1152 % 2 ^ 192 : ℕ) : ℤ) - y

/-- `i` belongs to a ray of `R`, and its place is that of the highest digit for this ray in the numbers of the table; `t` is the position of the first ray. -/
def HasPlace (t d : ℕ) (R : List Ray) (i : SignedRay) : Prop := ∃ k, ∃ h : k < R.length, i.ray = R[k] ∧ i.place = t + (d + 1) * k + d

theorem hasPlace_cons {t d : ℕ} {r : Ray} {R : List Ray} {i : SignedRay} :
    HasPlace t d (r :: R) i ↔ (i.ray = r ∧ i.place = t + d) ∨ HasPlace (t + d + 1) d R i := by
  constructor
  · rintro ⟨k, h, e, e'⟩
    cases k with
    | zero => exact .inl ⟨e, by simpa using e'⟩
    | succ k => exact .inr ⟨k, by simpa using h, by simpa using e, by rw [e']; ring⟩
  · rintro (⟨e, e'⟩ | ⟨k, h, e, e'⟩)
    · exact ⟨0, by simp, by simpa using e, by simpa using e'⟩
    · exact ⟨k + 1, by simpa using h, by simpa using e, by rw [e']; ring⟩

theorem sortRays_spec {a y d : ℕ} {k : WallTable → List SignedRay → List SignedRay → List SignedRay → Bool} :
    ∀ (R : List Ray) (t m o : ℕ) (P N Z : List SignedRay),
    sortRays a y d R t m o P N Z k = true → ∃ P' N' Z', k ⟨m + 2 ^ t * digitNum (d + 1) Ray.nonzero R, o + 2 ^ t * digitNum (d + 1) (fun _ => 1) R,
      2 ^ d * (o + 2 ^ t * digitNum (d + 1) (fun _ => 1) R), t + (d + 1) * R.length⟩ P' N' Z' = true ∧
      (∀ i, i ∈ P' ↔ i ∈ P ∨ (HasPlace t d R i ∧ 0 < i.value ∧ formValue a y i.ray = i.value)) ∧
      (∀ i, i ∈ N' ↔ i ∈ N ∨ (HasPlace t d R i ∧ 0 < i.value ∧ formValue a y i.ray = -i.value)) ∧
      (∀ i, i ∈ Z' ↔ i ∈ Z ∨ (HasPlace t d R i ∧ i.value = 0 ∧ formValue a y i.ray = 0))
  | [], t, m, o, P, N, Z, h => by
    have h0 : ∀ i, ¬HasPlace t d [] i := fun i ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero _)
    refine ⟨P, N, Z, ?_, fun i => by simp [h0], fun i => by simp [h0], fun i => by simp [h0]⟩
    rw [sortRays] at h
    simpa [digitNum, Nat.shiftLeft_eq, mul_comm] using h
  | r :: R, t, m, o, P, N, Z, h => by
    rw [sortRays] at h
    simp only [letNat_eq] at h
    have hD : ∀ (f : Ray → ℕ) (m : ℕ), m + (f r) <<< t + 2 ^ (t + d + 1) * digitNum (d + 1) f R = m + 2 ^ t * digitNum (d + 1) f (r :: R) := fun f m => by
      rw [digitNum, Nat.shiftLeft_eq, add_assoc t d 1, pow_add 2 t (d + 1)]; ring
    have hD1 := hD Ray.nonzero m
    have hD2 := hD (fun _ => 1) o
    have hD3 : t + d + 1 + (d + 1) * R.length = t + (d + 1) * (r :: R).length := by rw [List.length_cons]; ring
    have hv : formValue a y r = (((r.num * a) >>> 1152 % 2 ^ 192 : ℕ) : ℤ) - y := rfl
    change (match (r.num * a) >>> 1152 % 2 ^ 192 - y with
      | .succ x => sortRays a y d R (t + d + 1) (m + r.nonzero <<< t) (o + 1 <<< t) (⟨r, .succ x, t + d⟩ :: P) N Z k
      | 0 => match y - (r.num * a) >>> 1152 % 2 ^ 192 with
        | .succ x => sortRays a y d R (t + d + 1) (m + r.nonzero <<< t) (o + 1 <<< t) P (⟨r, .succ x, t + d⟩ :: N) Z k
        | 0 => sortRays a y d R (t + d + 1) (m + r.nonzero <<< t) (o + 1 <<< t) P N (⟨r, 0, t + d⟩ :: Z) k) = true at h
    generalize (r.num * a) >>> 1152 % 2 ^ 192 = X at h hv
    have ext : ∀ (i : SignedRay) (x : ℕ), i = ⟨r, x, t + d⟩ ↔ i.ray = r ∧ i.place = t + d ∧ i.value = x := by
      rintro ⟨r', x', e'⟩ x; simp only [SignedRay.mk.injEq]; tauto
    split at h
    · next x hx =>
      obtain ⟨P', N', Z', h1, h2, h3, h4⟩ := sortRays_spec R _ _ _ _ _ _ h
      rw [hD1, hD2, hD3] at h1
      refine ⟨P', N', Z', h1, fun i => ?_, fun i => ?_, fun i => ?_⟩
      · rw [h2, hasPlace_cons, List.mem_cons, ext]
        constructor
        · rintro ((⟨e1, e2, e3⟩ | h) | ⟨h, h'⟩)
          · exact .inr ⟨.inl ⟨e1, e2⟩, by omega, by rw [e1]; omega⟩
          · exact .inl h
          · exact .inr ⟨.inr h, h'⟩
        · rintro (h | ⟨⟨e1, e2⟩ | h, h5, h6⟩)
          · exact .inl (.inr h)
          · rw [e1] at h6; exact .inl (.inl ⟨e1, e2, by omega⟩)
          · exact .inr ⟨h, h5, h6⟩
      · rw [h3, hasPlace_cons]
        refine or_congr_right (and_congr_left fun h5 => (or_iff_right ?_).symm)
        rintro ⟨e1, -⟩; rw [e1] at h5; omega
      · rw [h4, hasPlace_cons]
        refine or_congr_right (and_congr_left fun h5 => (or_iff_right ?_).symm)
        rintro ⟨e1, -⟩; rw [e1] at h5; omega
    · next hx =>
      split at h
      · next x hx' =>
        obtain ⟨P', N', Z', h1, h2, h3, h4⟩ := sortRays_spec R _ _ _ _ _ _ h
        rw [hD1, hD2, hD3] at h1
        refine ⟨P', N', Z', h1, fun i => ?_, fun i => ?_, fun i => ?_⟩
        · rw [h2, hasPlace_cons]
          refine or_congr_right (and_congr_left fun h5 => (or_iff_right ?_).symm)
          rintro ⟨e1, -⟩; rw [e1] at h5; omega
        · rw [h3, hasPlace_cons, List.mem_cons, ext]
          constructor
          · rintro ((⟨e1, e2, e3⟩ | h) | ⟨h, h'⟩)
            · exact .inr ⟨.inl ⟨e1, e2⟩, by omega, by rw [e1]; omega⟩
            · exact .inl h
            · exact .inr ⟨.inr h, h'⟩
          · rintro (h | ⟨⟨e1, e2⟩ | h, h5, h6⟩)
            · exact .inl (.inr h)
            · rw [e1] at h6; exact .inl (.inl ⟨e1, e2, by omega⟩)
            · exact .inr ⟨h, h5, h6⟩
        · rw [h4, hasPlace_cons]
          refine or_congr_right (and_congr_left fun h5 => (or_iff_right ?_).symm)
          rintro ⟨e1, -⟩; rw [e1] at h5; omega
      · next hx' =>
        obtain ⟨P', N', Z', h1, h2, h3, h4⟩ := sortRays_spec R _ _ _ _ _ _ h
        rw [hD1, hD2, hD3] at h1
        refine ⟨P', N', Z', h1, fun i => ?_, fun i => ?_, fun i => ?_⟩
        · rw [h2, hasPlace_cons]
          refine or_congr_right (and_congr_left fun h5 => (or_iff_right ?_).symm)
          rintro ⟨e1, -⟩; rw [e1] at h5; omega
        · rw [h3, hasPlace_cons]
          refine or_congr_right (and_congr_left fun h5 => (or_iff_right ?_).symm)
          rintro ⟨e1, -⟩; rw [e1] at h5; omega
        · rw [h4, hasPlace_cons, List.mem_cons, ext]
          constructor
          · rintro ((⟨e1, e2, e3⟩ | h) | ⟨h, h'⟩)
            · exact .inr ⟨.inl ⟨e1, e2⟩, by omega, by rw [e1]; omega⟩
            · exact .inl h
            · exact .inr ⟨.inr h, h'⟩
          · rintro (h | ⟨⟨e1, e2⟩ | h, h5, h6⟩)
            · exact .inl (.inr h)
            · exact .inl (.inl ⟨e1, e2, h5⟩)
            · exact .inr ⟨h, h5, h6⟩

/-! ## The digits for a list of rays -/

/-- The numbers that `addRayDigits` computes, in the base `2 ^ b`. -/
def rayDigits (b : ℕ) (L : List SignedRay) : RayDigits := ⟨digitNum b (fun i => i.ray.nonzero) L, digitNum b (fun i => 2 ^ i.place) L,
    digitNum b (fun _ => 1) L⟩

theorem addRayDigits_eq {b : ℕ} {k : ℕ → RayDigits → Bool} : ∀ (L M : List SignedRay), addRayDigits b L (b * M.length) (rayDigits b M) k =
    k (b * (M ++ L).length) (rayDigits b (M ++ L))
  | [], M => by rw [addRayDigits, List.append_nil]
  | i :: L, M => by
    have h := addRayDigits_eq (b := b) (k := k) L (M ++ [i])
    rw [List.append_assoc, List.singleton_append] at h
    rw [addRayDigits, letNat_eq, ← h]
    congr 1
    · rw [List.length_append]; rfl
    · simp only [rayDigits, digitNum_append, digitNum, RayDigits.mk.injEq, mul_zero, zero_add]
      refine ⟨?_, ?_, ?_⟩
      · change _ + i.ray.nonzero <<< _ = _
        rw [Nat.shiftLeft_eq, mul_comm]
      · change _ + 1 <<< (i.place + _) = _
        rw [Nat.shiftLeft_eq, pow_add]; ring
      · change _ + 1 <<< _ = _
        rw [Nat.shiftLeft_eq, mul_comm]

/-! ## New rays -/

/-- What `newRay` tests: `r` is the ray between `i` and `j`, in terms of the numbers of the rays. -/
def IsNewRay (i j : SignedRay) (r : Ray) : Prop := ∃ g, 0 < g ∧ g ≤ 2 ^ 120 ∧
  g * r.num + (i.value + j.value) * offset = j.value * i.ray.num + i.value * j.ray.num + g * offset ∧ r.num ||| maxNum = maxNum ∧
  j.value * i.ray.size + i.value * j.ray.size ≤ 2 ^ 180 ∧ r.size = (j.value * i.ray.size + i.value * j.ray.size) / g ∧
    r.nonzero = (i.ray.nonzero ||| j.ray.nonzero) * 2

theorem newRay_spec {i j : SignedRay} {k : Ray → Bool} (h : newRay i.value j.value i.ray j.ray (Nat.lor i.ray.nonzero j.ray.nonzero) k = true) :
    ∃ r, IsNewRay i j r ∧ k r = true := by
  unfold newRay at h
  simp only [letNat_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨_, ⟨_, Nat.le_of_ble_eq_true h4, Nat.le_of_ble_eq_true h5, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2,
    Nat.le_of_ble_eq_true h3, rfl, rfl⟩, h6⟩

theorem abs_new_coord_lt {g : ℕ} {x y a b c : ℤ} {s : ℤ} (hg : g ≤ 2 ^ 120) (hc : |c| ≤ 2 ^ 62) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y * |a| + x * |b| ≤ s) (hs : s ≤ 2 ^ 180) : |g * c - (y * a + x * b)| < 2 ^ 191 := by
  have h1 : |(g : ℤ) * c| ≤ 2 ^ 120 * 2 ^ 62 := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast hg) hc (abs_nonneg _) (by norm_num)
  have h2 := abs_sub ((g : ℤ) * c) (y * a + x * b)
  have h3 := abs_add_le (y * a) (x * b)
  rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy] at h3
  norm_num at *
  linarith

/-- In terms of coordinates: a positive multiple of the new ray is a combination of the old ones. -/
theorem IsNewRay.spec {K : List Int6} {i j : SignedRay} {r : Ray} (h : IsNewRay i j r) (hi : GoodRay K i.ray) (hj : GoodRay K j.ray) : ∃ g : ℕ, 0 < g ∧
    (∀ k < 6, (g : ℤ) * coord r k = j.value * coord i.ray k + i.value * coord j.ray k) ∧ r.num < 2 ^ 1344 ∧ (∀ i < 7, rayDigit r.num i < 2 ^ 62) ∧
    coord r 0 + coord r 1 + coord r 2 + coord r 3 + coord r 4 + coord r 5 + coord r 6 = 0 ∧
    |coord r 0| + |coord r 1| + |coord r 2| + |coord r 3| + |coord r 4| + |coord r 5| ≤ r.size ∧ r.nonzero = (i.ray.nonzero ||| j.ray.nonzero) * 2 := by
  obtain ⟨g, h0, hg, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h6, h7⟩ := le_maxNum h2
  have hc : ∀ k < 7, |coord r k| ≤ 2 ^ 62 := fun k hk => by have := h7 k hk; rw [abs_le, coord]; constructor <;> omega
  have e := congrArg (Nat.cast (R := ℤ)) h1
  push_cast at e
  rw [num_eq_sevenDigits h6, num_eq_sevenDigits hi.lt, num_eq_sevenDigits hj.lt] at e
  have hx : (0 : ℤ) ≤ i.value := by positivity
  have hy : (0 : ℤ) ≤ j.value := by positivity
  have hs : (j.value * i.ray.size + i.value * j.ray.size : ℤ) ≤ 2 ^ 180 := by exact_mod_cast h3
  have hS : ∀ k < 6, (j.value : ℤ) * |coord i.ray k| + i.value * |coord j.ray k| ≤ j.value * i.ray.size + i.value * j.ray.size := fun k hk => by
    have a := hi.size; have b := hj.size
    have a' : |coord i.ray k| ≤ i.ray.size := by
      interval_cases k <;> linarith [abs_nonneg (coord i.ray 0), abs_nonneg (coord i.ray 1), abs_nonneg (coord i.ray 2), abs_nonneg (coord i.ray 3),
        abs_nonneg (coord i.ray 4), abs_nonneg (coord i.ray 5)]
    have b' : |coord j.ray k| ≤ j.ray.size := by
      interval_cases k <;> linarith [abs_nonneg (coord j.ray 0), abs_nonneg (coord j.ray 1), abs_nonneg (coord j.ray 2), abs_nonneg (coord j.ray 3),
        abs_nonneg (coord j.ray 4), abs_nonneg (coord j.ray 5)]
    exact add_le_add (mul_le_mul_of_nonneg_left a' hy) (mul_le_mul_of_nonneg_left b' hx)
  have B := fun k (hk : k < 6) => abs_new_coord_lt hg (hc k (by omega)) hx hy (hS k hk) hs
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := sevenDigits_eq_zero (B 0 (by omega)) (B 1 (by omega)) (B 2 (by omega)) (B 3 (by omega)) (B 4 (by omega))
    (B 5 (by omega))
    (g := g * coord r 6 - (j.value * coord i.ray 6 + i.value * coord j.ray 6)) (by simp only [sevenDigits] at e ⊢; linear_combination e)
  have E : ∀ k < 6, (g : ℤ) * coord r k = j.value * coord i.ray k + i.value * coord j.ray k := fun k hk => by
    interval_cases k <;> linarith
  have h0' : (0 : ℤ) < g := by exact_mod_cast h0
  refine ⟨g, h0, E, h6, h7, ?_, ?_, h5⟩
  · have := hi.sum; have := hj.sum
    refine (mul_eq_zero.mp (?_ : (g : ℤ) * _ = 0)).resolve_left h0'.ne'
    linear_combination e0 + e1 + e2 + e3 + e4 + e5 + e6 + (j.value : ℤ) * hi.sum + (i.value : ℤ) * hj.sum
  · have A : ∀ k < 6, (g : ℤ) * |coord r k| ≤ j.value * |coord i.ray k| + i.value * |coord j.ray k| := fun k hk => by
      rw [← abs_of_pos h0', ← abs_mul, E k hk]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
    have h8 : (|coord r 0| + |coord r 1| + |coord r 2| + |coord r 3| + |coord r 4| + |coord r 5|) * g ≤
      ((j.value * i.ray.size + i.value * j.ray.size : ℕ) : ℤ) := by
      push_cast
      linarith [A 0 (by omega), A 1 (by omega), A 2 (by omega), A 3 (by omega), A 4 (by omega), A 5 (by omega),
        mul_le_mul_of_nonneg_left hi.size hy, mul_le_mul_of_nonneg_left hj.size hx]
    rw [h4]
    push_cast at h8 ⊢
    exact (Int.le_ediv_iff_mul_le h0').mpr h8

theorem newRaysFrom_spec {i : SignedRay} {W b c x : ℕ} {k : List Ray → Bool} {w : SignedRay → ℕ} : ∀ (F L : List SignedRay) (t : ℕ) (A : List Ray),
    W >>> t = digitNum b w L → (∀ j ∈ L, w j < 2 ^ b) → newRaysFrom i W b c x F L t A k = true →
    ∃ A', k A' = true ∧ (∀ r ∈ A, r ∈ A') ∧ (∀ r ∈ A', r ∈ A ∨ ∃ j ∈ L, IsNewRay i j r) ∧
      ∀ j ∈ L, w j ≠ 0 → ∃ r ∈ A', IsNewRay i j r
  | [], L, t, A, hW, _, h => by
    rw [newRaysFrom, Bool.and_eq_true] at h
    have h0 := digitNum_eq_zero (hW.symm.trans (Nat.eq_of_beq_eq_true h.1))
    exact ⟨A, h.2, fun _ h => h, fun _ h => .inl h, fun j hj h' => absurd (h0 j hj) h'⟩
  | _ :: F, L, t, A, hW, hw, h => by
    rw [newRaysFrom] at h
    split at h
    · next h1 =>
      have h0 := digitNum_eq_zero (hW.symm.trans (Nat.eq_of_beq_eq_true h1))
      exact ⟨A, h, fun _ h => h, fun _ h => .inl h, fun j hj h' => absurd (h0 j hj) h'⟩
    · simp only [letNat_eq, Bool.and_eq_true] at h
      obtain ⟨h1, h⟩ := h
      generalize ((((((W.shiftRight t).gcd x).mul 2).shiftRight b).sub 1).div c).mod c = v at h h1
      split at h
      · cases h
      · next r y e L' hd =>
        obtain ⟨r', hr', h⟩ := newRay_spec (j := ⟨r, y, e⟩) h
        have hv : v < L.length := by
          by_contra H
          rw [List.drop_eq_nil_of_le (not_lt.mp H)] at hd
          cases hd
        obtain ⟨h2, h3⟩ := digitNum_split v L hw hv.le
        have h1' : W >>> t % 2 ^ (b * v) = 0 := by
          have := Nat.eq_of_beq_eq_true h1
          change W >>> t % (1 <<< (b * v)) = 0 at this
          rwa [Nat.one_shiftLeft] at this
        rw [hW, h2] at h1'
        have h0 := digitNum_eq_zero h1'
        rw [← hW, hd] at h3
        have hmem : ∀ j ∈ (⟨r, y, e⟩ :: L' : List SignedRay), j ∈ L := fun j hj => List.mem_of_mem_drop (hd ▸ hj)
        have h4 : W >>> (t + b * v + b) = digitNum b w L' := by
          rw [add_assoc, Nat.shiftRight_add, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ (b * v), h3, Nat.shiftRight_eq_div_pow, digitNum,
            Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt (hw _ (hmem _ List.mem_cons_self)), add_zero]
        obtain ⟨A', h5, h6, h7, h8⟩ := newRaysFrom_spec F L' _ _ h4 (fun j hj => hw j (hmem j (List.mem_cons_of_mem _ hj))) h
        refine ⟨A', h5, fun r hr => h6 r (List.mem_cons_of_mem _ hr), fun r hr => ?_, fun j hj hj' => ?_⟩
        · rcases h7 r hr with h9 | ⟨j, hj, h9⟩
          · rcases List.mem_cons.mp h9 with rfl | h9
            · exact .inr ⟨_, hmem _ List.mem_cons_self, hr'⟩
            · exact .inl h9
          · exact .inr ⟨j, hmem j (List.mem_cons_of_mem _ hj), h9⟩
        · rw [← List.take_append_drop v L, hd, List.mem_append, List.mem_cons] at hj
          rcases hj with hj | rfl | hj
          · exact absurd (h0 j hj) hj'
          · exact ⟨r', h6 _ List.mem_cons_self, hr'⟩
          · exact h8 j hj hj'

theorem newRays_spec {D : WallTable} {N : List SignedRay} {S : RayDigits} {b c x : ℕ} {k : List Ray → Bool} {w : SignedRay → SignedRay → ℕ} :
    ∀ (P : List SignedRay) (A : List Ray),
    (∀ i ∈ P, Nat.land ((S.ones.shiftLeft D.width).sub (Nat.xor (D.raysInFace S.ones (Nat.lor S.nonzero (i.ray.nonzero.mul S.ones)))
      ((S.ones.shiftLeft i.place).add S.places)))
      (S.ones.shiftLeft D.width) = digitNum b (w i) N) → (∀ i ∈ P, ∀ j ∈ N, w i j < 2 ^ b) → newRays D N S b c x P A k = true →
    ∃ A', k A' = true ∧ (∀ r ∈ A, r ∈ A') ∧ (∀ r ∈ A', r ∈ A ∨ ∃ i ∈ P, ∃ j ∈ N, IsNewRay i j r) ∧
      ∀ i ∈ P, ∀ j ∈ N, w i j ≠ 0 → ∃ r ∈ A', IsNewRay i j r
  | [], A, _, _, h => ⟨A, h, fun _ h => h, fun _ h => .inl h, fun _ h => absurd h List.not_mem_nil⟩
  | i :: P, A, hW, hw, h => by
    rw [newRays] at h
    obtain ⟨A₁, h1, h2, h3, h4⟩ := newRaysFrom_spec (w := w i) N N 0 A (by rw [Nat.shiftRight_zero]; exact hW i List.mem_cons_self)
      (hw i List.mem_cons_self) h
    obtain ⟨A₂, h5, h6, h7, h8⟩ := newRays_spec P A₁ (fun i hi => hW i (List.mem_cons_of_mem _ hi))
      (fun i hi => hw i (List.mem_cons_of_mem _ hi)) h1
    refine ⟨A₂, h5, fun r hr => h6 r (h2 r hr), fun r hr => ?_, List.forall_mem_cons.mpr ⟨fun j hj hj' => ?_, h8⟩⟩
    · rcases h7 r hr with h | ⟨i', hi', h⟩
      · rcases h3 r h with h | ⟨j, hj, h⟩
        · exact .inl h
        · exact .inr ⟨i, List.mem_cons_self, j, hj, h⟩
      · exact .inr ⟨i', List.mem_cons_of_mem _ hi', h⟩
    · obtain ⟨r, hr, h⟩ := h4 j hj hj'
      exact ⟨r, h6 r hr, h⟩

theorem addWall_spec {t : ℕ} {k : List Ray → Bool} : ∀ (L : List SignedRay) (A : List Ray), addWall t L A k = true →
    ∃ A', k A' = true ∧ ∀ r, r ∈ A' ↔ r ∈ A ∨ ∃ i ∈ L, r = ⟨i.ray.num, i.ray.size, i.ray.nonzero * 2 + t⟩
  | [], A, h => ⟨A, h, fun r => by simp⟩
  | ⟨⟨p, s, n⟩, _, _⟩ :: L, A, h => by
    rw [addWall, letNat_eq] at h
    obtain ⟨A', h1, h2⟩ := addWall_spec L _ h
    refine ⟨A', h1, fun r => ?_⟩
    simp only [h2, List.mem_cons, or_and_right, exists_or, exists_eq_left]
    change (r = ⟨p, s, n * 2 + t⟩ ∨ _) ∨ _ ↔ _
    tauto

/-! ## The rays in a face -/

/-- The table for a cone with `d` walls and the rays `R`. -/
def wallTable (d : ℕ) (R : List Ray) : WallTable :=
  ⟨digitNum (d + 1) Ray.nonzero R, digitNum (d + 1) (fun _ => 1) R, 2 ^ d * digitNum (d + 1) (fun _ => 1) R, (d + 1) * R.length⟩

theorem land_pow {x d : ℕ} (h : x < 2 ^ d) : x &&& 2 ^ d = 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases e : d = i
  · subst e; rw [Nat.testBit_lt_two_pow h]; rfl
  · simp [e]

/-- The digit of `WallTable.raysInFace` for one face: the walls that do not contain the face are the binary digits of `v`. -/
def faceDigits (d : ℕ) (R : List Ray) (v : ℕ) : ℕ := digitNum (d + 1) (fun r => if r.nonzero ||| v = v then 2 ^ d else 0) R

theorem faceDigits_eq {d v : ℕ} {R : List Ray} (hR : ∀ r ∈ R, r.nonzero < 2 ^ d) (hv : v < 2 ^ d) :
    (2 ^ d * digitNum (d + 1) (fun _ => 1) R - ((digitNum (d + 1) Ray.nonzero R ||| v * digitNum (d + 1) (fun _ => 1) R) - v *
      digitNum (d + 1) (fun _ => 1) R)) &&&
      2 ^ d * digitNum (d + 1) (fun _ => 1) R = faceDigits d R v := by
  have hd : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hle : ∀ r : Ray, v ≤ r.nonzero ||| v := fun r => Nat.right_le_or
  have hlt : ∀ r ∈ R, r.nonzero ||| v < 2 ^ d := fun r hr => Nat.or_lt_two_pow (hR r hr) hv
  rw [digitNum_mul, digitNum_mul, digitNum_lor (fun r hr => (hR r hr).trans hd) (fun _ _ => by omega), digitNum_sub (fun r _ => by simpa using hle r),
    digitNum_sub (fun r hr => by have := hlt r hr; simp only [mul_one]; omega), digitNum_land (fun _ _ => by omega) (fun _ _ => by omega)]
  refine digitNum_congr fun r hr => ?_
  simp only [mul_one]
  split
  · next h => rw [h]; simp
  · next h =>
    have h1 := hle r
    have h2 := hlt r hr
    have h3 : 2 ^ d - ((r.nonzero ||| v) - v) < 2 ^ d := by omega
    exact land_pow h3

theorem faceDigits_lt {d v : ℕ} {R : List Ray} : faceDigits d R v < 2 ^ ((d + 1) * R.length) :=
  digitNum_lt fun r _ => by
    have hd : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    split <;> omega

theorem faceDigits_testBit {d v k : ℕ} {R : List Ray} (hk : k < R.length) :
    (faceDigits d R v).testBit ((d + 1) * k + d) = true ↔ R[k].nonzero ||| v = v := by
  rw [faceDigits, digitNum_testBit (by omega) fun r _ => ?_]
  · simp only [hk, exists_true_left]
    split <;> simp_all
  · have hd : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    split <;> omega

theorem of_faceDigits_testBit {d v j : ℕ} {R : List Ray} (h : (faceDigits d R v).testBit j = true) : ∃ k, ∃ hk : k < R.length, j = (d + 1) * k + d ∧
    R[k].nonzero ||| v = v := by
  have hd : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hj := Nat.div_add_mod j (d + 1)
  rw [← hj, faceDigits, digitNum_testBit (Nat.mod_lt _ (by omega)) fun r _ => by split <;> omega] at h
  obtain ⟨hk, h⟩ := h
  split at h
  · next h1 =>
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact ⟨_, hk, hj.symm.trans (congrArg ((d + 1) * (j / (d + 1)) + ·) h.symm), h1⟩
  · simp at h

theorem digitwise_raysInFace {b H M O : ℕ} {L : List SignedRay} {v : SignedRay → ℕ} (hH : H < 2 ^ b) (hM : M < 2 ^ b) (hO : ∀ x ∈ L, O * v x < 2 ^ b)
    (h : ∀ x ∈ L, (M ||| O * v x) - O * v x ≤ H) :
    (H * digitNum b (fun _ => 1) L - ((M * digitNum b (fun _ => 1) L ||| O * digitNum b v L) - O * digitNum b v L)) &&& H * digitNum b (fun _ => 1) L =
      digitNum b (fun x => (H - ((M ||| O * v x) - O * v x)) &&& H) L := by
  rw [digitNum_mul, digitNum_mul, digitNum_mul, digitNum_lor, digitNum_sub, digitNum_sub, digitNum_land]
  · simp only [mul_one]
  · exact fun x _ => lt_of_le_of_lt (Nat.sub_le _ _) (by simpa using hH)
  · exact fun x _ => by simpa using hH
  · intro x hx; simpa using h x hx
  · exact fun x _ => Nat.right_le_or
  · exact fun x _ => by simpa using hM
  · exact hO

theorem raysInFace_eq {d : ℕ} {R : List Ray} {L : List SignedRay} {v : SignedRay → ℕ} (hR : ∀ r ∈ R, r.nonzero < 2 ^ d) (hv : ∀ x ∈ L, v x < 2 ^ d) :
    (wallTable d R).raysInFace (digitNum ((d + 1) * R.length + 1) (fun _ => 1) L) (digitNum ((d + 1) * R.length + 1) v L) =
    digitNum ((d + 1) * R.length + 1) (fun x => faceDigits d R (v x)) L := by
  have hd : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hT : 2 ^ ((d + 1) * R.length) < 2 ^ ((d + 1) * R.length + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1 : 2 ^ d * digitNum (d + 1) (fun _ => 1) R < 2 ^ ((d + 1) * R.length) := by rw [digitNum_mul]; exact digitNum_lt fun _ _ => by omega
  have h2 : digitNum (d + 1) Ray.nonzero R < 2 ^ ((d + 1) * R.length) := digitNum_lt fun r hr => (hR r hr).trans hd
  have h3 : ∀ x ∈ L, v x * digitNum (d + 1) (fun _ => 1) R < 2 ^ ((d + 1) * R.length) := fun x hx => by
    rw [digitNum_mul]; exact digitNum_lt fun _ _ => by have := hv x hx; omega
  have h4 : ∀ x ∈ L, (digitNum (d + 1) Ray.nonzero R ||| v x * digitNum (d + 1) (fun _ => 1) R) - v x * digitNum (d + 1) (fun _ => 1) R ≤
      2 ^ d * digitNum (d + 1) (fun _ => 1) R := fun x hx => by
    have h5 := hv x hx
    rw [digitNum_mul, digitNum_mul, digitNum_lor (fun r hr => (hR r hr).trans hd) (fun _ _ => by omega), digitNum_sub (fun r _ => by
      simpa using Nat.right_le_or)]
    refine digitNum_mono fun r hr => ?_
    have := Nat.or_lt_two_pow (hR r hr) h5
    simp only [mul_one]; omega
  change (2 ^ d * digitNum (d + 1) (fun _ => 1) R * digitNum ((d + 1) * R.length + 1) (fun _ => 1) L -
    ((digitNum (d + 1) Ray.nonzero R * digitNum ((d + 1) * R.length + 1) (fun _ => 1) L |||
    digitNum ((d + 1) * R.length + 1) v L * digitNum (d + 1) (fun _ => 1) R) - digitNum ((d + 1) * R.length + 1) v L * digitNum (d + 1) (fun _ => 1) R)) &&&
    2 ^ d * digitNum (d + 1) (fun _ => 1) R * digitNum ((d + 1) * R.length + 1) (fun _ => 1) L = _
  rw [mul_comm (digitNum ((d + 1) * R.length + 1) v L), digitwise_raysInFace (h1.trans hT) (h2.trans hT) (fun x hx => by
    rw [mul_comm]; exact (h3 x hx).trans hT)
    (fun x hx => by rw [mul_comm]; exact h4 x hx)]
  refine digitNum_congr fun x hx => ?_
  rw [← faceDigits_eq hR (hv x hx), mul_comm (v x)]

theorem two_pow_or {a b : ℕ} (h : a ≠ b) : 2 ^ a + 2 ^ b = 2 ^ a ||| 2 ^ b := by
  rcases lt_or_gt_of_ne h with h | h
  · have := Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num : 1 < 2) h) 1
    rw [mul_one] at this
    rw [add_comm, this, Nat.or_comm]
  · have := Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num : 1 < 2) h) 1
    rwa [mul_one] at this

/-- If only the rays at the places `e` and `e'` are found, then `faceDigits` is the sum of the two powers of 2. -/
theorem faceDigits_two {d v e e' : ℕ} {R : List Ray} (hne : e ≠ e') (h : ∀ k (hk : k < R.length), R[k].nonzero ||| v = v ↔ (d + 1) * k + d = e ∨
    (d + 1) * k + d = e')
    (he : ∃ k, k < R.length ∧ (d + 1) * k + d = e) (he' : ∃ k, k < R.length ∧ (d + 1) * k + d = e') : faceDigits d R v = 2 ^ e + 2 ^ e' := by
  rw [two_pow_or hne]
  refine Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.mpr ?_
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro hj
    obtain ⟨k, hk, rfl, h1⟩ := of_faceDigits_testBit hj
    exact ((h k hk).mp h1).imp Eq.symm Eq.symm
  · rintro (rfl | rfl)
    · obtain ⟨k, hk, rfl⟩ := he; exact (faceDigits_testBit hk).mpr ((h k hk).mpr (.inl rfl))
    · obtain ⟨k, hk, rfl⟩ := he'; exact (faceDigits_testBit hk).mpr ((h k hk).mpr (.inr rfl))

end NearSept.Within
