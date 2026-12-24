module

public import MathlibSubset
public import SeptopertFamilyKernel.Digits
public import MinimalityExtra.FamilyCubeSound

/-!
# The cone steps of the kernel checker are correct

`cut_spec`: if the test of a cut succeeds, then the tests for both parts succeed for lists of rays that generate the two cones.
-/

@[expose] public section

namespace NearSept.Kernel
open DoubleDescription NearSept.Cube

/-! ## The programs, without their continuations -/

/-- The value of the form `a` at a ray. -/
def vl (a y : ℕ) (r : Ra) : ℤ := (((r.p * a) >>> 1152 % 2 ^ 192 : ℕ) : ℤ) - y

/-- `i` belongs to a ray of `R`, and its digit has the right place. -/
def At (t d : ℕ) (R : List Ra) (i : An) : Prop := ∃ k, ∃ h : k < R.length, i.r = R[k] ∧ i.e = t + (d + 1) * k + d

theorem at_cons {t d : ℕ} {r : Ra} {R : List Ra} {i : An} : At t d (r :: R) i ↔ (i.r = r ∧ i.e = t + d) ∨ At (t + d + 1) d R i := by
  constructor
  · rintro ⟨k, h, e, e'⟩
    cases k with
    | zero => exact .inl ⟨e, by simpa using e'⟩
    | succ k => exact .inr ⟨k, by simpa using h, by simpa using e, by rw [e']; ring⟩
  · rintro (⟨e, e'⟩ | ⟨k, h, e, e'⟩)
    · exact ⟨0, by simp, by simpa using e, by simpa using e'⟩
    · exact ⟨k + 1, by simpa using h, by simpa using e, by rw [e']; ring⟩

theorem scan_spec {a y d : ℕ} {k : Ds → List An → List An → List An → Bool} : ∀ (R : List Ra) (t m o : ℕ) (P N Z : List An),
    scan a y d R t m o P N Z k = true → ∃ P' N' Z', k ⟨m + 2 ^ t * pk (d + 1) Ra.n R, o + 2 ^ t * pk (d + 1) (fun _ => 1) R,
      2 ^ d * (o + 2 ^ t * pk (d + 1) (fun _ => 1) R), t + (d + 1) * R.length⟩ P' N' Z' = true ∧
      (∀ i, i ∈ P' ↔ i ∈ P ∨ (At t d R i ∧ 0 < i.x ∧ vl a y i.r = i.x)) ∧
      (∀ i, i ∈ N' ↔ i ∈ N ∨ (At t d R i ∧ 0 < i.x ∧ vl a y i.r = -i.x)) ∧
      (∀ i, i ∈ Z' ↔ i ∈ Z ∨ (At t d R i ∧ i.x = 0 ∧ vl a y i.r = 0))
  | [], t, m, o, P, N, Z, h => by
    have h0 : ∀ i, ¬At t d [] i := fun i ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero _)
    refine ⟨P, N, Z, ?_, fun i => by simp [h0], fun i => by simp [h0], fun i => by simp [h0]⟩
    rw [scan] at h
    simpa [pk, Nat.shiftLeft_eq, mul_comm] using h
  | r :: R, t, m, o, P, N, Z, h => by
    rw [scan] at h
    simp only [fN_eq] at h
    have hD : ∀ (f : Ra → ℕ) (m : ℕ), m + (f r) <<< t + 2 ^ (t + d + 1) * pk (d + 1) f R = m + 2 ^ t * pk (d + 1) f (r :: R) := fun f m => by
      rw [pk, Nat.shiftLeft_eq, add_assoc t d 1, pow_add 2 t (d + 1)]; ring
    have hD1 := hD Ra.n m
    have hD2 := hD (fun _ => 1) o
    have hD3 : t + d + 1 + (d + 1) * R.length = t + (d + 1) * (r :: R).length := by rw [List.length_cons]; ring
    have hv : vl a y r = (((r.p * a) >>> 1152 % 2 ^ 192 : ℕ) : ℤ) - y := rfl
    change (match (r.p * a) >>> 1152 % 2 ^ 192 - y with
      | .succ x => scan a y d R (t + d + 1) (m + r.n <<< t) (o + 1 <<< t) (⟨r, .succ x, t + d⟩ :: P) N Z k
      | 0 => match y - (r.p * a) >>> 1152 % 2 ^ 192 with
        | .succ x => scan a y d R (t + d + 1) (m + r.n <<< t) (o + 1 <<< t) P (⟨r, .succ x, t + d⟩ :: N) Z k
        | 0 => scan a y d R (t + d + 1) (m + r.n <<< t) (o + 1 <<< t) P N (⟨r, 0, t + d⟩ :: Z) k) = true at h
    generalize (r.p * a) >>> 1152 % 2 ^ 192 = X at h hv
    have ext : ∀ (i : An) (x : ℕ), i = ⟨r, x, t + d⟩ ↔ i.r = r ∧ i.e = t + d ∧ i.x = x := by
      rintro ⟨r', x', e'⟩ x; simp only [An.mk.injEq]; tauto
    split at h
    · next x hx =>
      obtain ⟨P', N', Z', h1, h2, h3, h4⟩ := scan_spec R _ _ _ _ _ _ h
      rw [hD1, hD2, hD3] at h1
      refine ⟨P', N', Z', h1, fun i => ?_, fun i => ?_, fun i => ?_⟩
      · rw [h2, at_cons, List.mem_cons, ext]
        constructor
        · rintro ((⟨e1, e2, e3⟩ | h) | ⟨h, h'⟩)
          · exact .inr ⟨.inl ⟨e1, e2⟩, by omega, by rw [e1]; omega⟩
          · exact .inl h
          · exact .inr ⟨.inr h, h'⟩
        · rintro (h | ⟨⟨e1, e2⟩ | h, h5, h6⟩)
          · exact .inl (.inr h)
          · rw [e1] at h6; exact .inl (.inl ⟨e1, e2, by omega⟩)
          · exact .inr ⟨h, h5, h6⟩
      · rw [h3, at_cons]
        refine or_congr_right (and_congr_left fun h5 => (or_iff_right ?_).symm)
        rintro ⟨e1, -⟩; rw [e1] at h5; omega
      · rw [h4, at_cons]
        refine or_congr_right (and_congr_left fun h5 => (or_iff_right ?_).symm)
        rintro ⟨e1, -⟩; rw [e1] at h5; omega
    · next hx =>
      split at h
      · next x hx' =>
        obtain ⟨P', N', Z', h1, h2, h3, h4⟩ := scan_spec R _ _ _ _ _ _ h
        rw [hD1, hD2, hD3] at h1
        refine ⟨P', N', Z', h1, fun i => ?_, fun i => ?_, fun i => ?_⟩
        · rw [h2, at_cons]
          refine or_congr_right (and_congr_left fun h5 => (or_iff_right ?_).symm)
          rintro ⟨e1, -⟩; rw [e1] at h5; omega
        · rw [h3, at_cons, List.mem_cons, ext]
          constructor
          · rintro ((⟨e1, e2, e3⟩ | h) | ⟨h, h'⟩)
            · exact .inr ⟨.inl ⟨e1, e2⟩, by omega, by rw [e1]; omega⟩
            · exact .inl h
            · exact .inr ⟨.inr h, h'⟩
          · rintro (h | ⟨⟨e1, e2⟩ | h, h5, h6⟩)
            · exact .inl (.inr h)
            · rw [e1] at h6; exact .inl (.inl ⟨e1, e2, by omega⟩)
            · exact .inr ⟨h, h5, h6⟩
        · rw [h4, at_cons]
          refine or_congr_right (and_congr_left fun h5 => (or_iff_right ?_).symm)
          rintro ⟨e1, -⟩; rw [e1] at h5; omega
      · next hx' =>
        obtain ⟨P', N', Z', h1, h2, h3, h4⟩ := scan_spec R _ _ _ _ _ _ h
        rw [hD1, hD2, hD3] at h1
        refine ⟨P', N', Z', h1, fun i => ?_, fun i => ?_, fun i => ?_⟩
        · rw [h2, at_cons]
          refine or_congr_right (and_congr_left fun h5 => (or_iff_right ?_).symm)
          rintro ⟨e1, -⟩; rw [e1] at h5; omega
        · rw [h3, at_cons]
          refine or_congr_right (and_congr_left fun h5 => (or_iff_right ?_).symm)
          rintro ⟨e1, -⟩; rw [e1] at h5; omega
        · rw [h4, at_cons, List.mem_cons, ext]
          constructor
          · rintro ((⟨e1, e2, e3⟩ | h) | ⟨h, h'⟩)
            · exact .inr ⟨.inl ⟨e1, e2⟩, by omega, by rw [e1]; omega⟩
            · exact .inl h
            · exact .inr ⟨.inr h, h'⟩
          · rintro (h | ⟨⟨e1, e2⟩ | h, h5, h6⟩)
            · exact .inl (.inr h)
            · exact .inl (.inl ⟨e1, e2, h5⟩)
            · exact .inr ⟨h, h5, h6⟩

theorem spread_eq {b : ℕ} {k : ℕ → Sp → Bool} : ∀ (L : List An) (t : ℕ) (S : Sp), spread b L t S k =
    k (t + b * L.length) ⟨S.n + 2 ^ t * pk b (fun i => i.r.n) L, S.e + 2 ^ t * pk b (fun i => 2 ^ i.e) L, S.o + 2 ^ t * pk b (fun _ => 1) L⟩
  | [], t, S => by simp [spread, pk]
  | i :: L, t, S => by
    rw [spread, fN_eq, spread_eq L]
    congr 1
    · rw [List.length_cons]; change t + b + b * L.length = _; ring
    · simp only [pk, Sp.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · change S.n + i.r.n <<< t + 2 ^ (t + b) * _ = _
        rw [Nat.shiftLeft_eq, pow_add]; ring
      · change S.e + 1 <<< (i.e + t) + 2 ^ (t + b) * _ = _
        rw [Nat.shiftLeft_eq, pow_add, pow_add]; ring
      · change S.o + 1 <<< t + 2 ^ (t + b) * _ = _
        rw [Nat.shiftLeft_eq, pow_add]; ring

/-- `r` is the ray between `i` and `j`. -/
def IsNew (i j : An) (r : Ra) : Prop := ∃ g, 0 < g ∧ g ≤ 2 ^ 120 ∧
  g * r.p + (i.x + j.x) * off = j.x * i.r.p + i.x * j.r.p + g * off ∧ r.p ||| top = top ∧
  j.x * i.r.s + i.x * j.r.s ≤ 2 ^ 180 ∧ r.s = (j.x * i.r.s + i.x * j.r.s) / g ∧ r.n = (i.r.n ||| j.r.n) * 2

theorem mk_spec {i j : An} {g : ℕ} {k : Ra → Bool} (h : mk i.x j.x i.r j.r (Nat.lor i.r.n j.r.n) g k = true) :
    ∃ r, IsNew i j r ∧ k r = true := by
  unfold mk at h
  simp only [fN_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨_, ⟨g, Nat.le_of_ble_eq_true h4, Nat.le_of_ble_eq_true h5, Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2,
    Nat.le_of_ble_eq_true h3, rfl, rfl⟩, h6⟩

theorem drop_eq : ∀ (n : ℕ) (L : List An), drop n L = L.drop n
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: L => drop_eq n L

theorem emit_spec {i : An} {W b c x : ℕ} {k : List Ra → ℕ → Bool} {w : An → ℕ} : ∀ (F L : List An) (t : ℕ) (A : List Ra) (G : ℕ),
    W >>> t = pk b w L → (∀ j ∈ L, w j < 2 ^ b) → emit i W b c x F L t A G k = true →
    ∃ A' G', k A' G' = true ∧ (∀ r ∈ A, r ∈ A') ∧ (∀ r ∈ A', r ∈ A ∨ ∃ j ∈ L, IsNew i j r) ∧
      ∀ j ∈ L, w j ≠ 0 → ∃ r ∈ A', IsNew i j r
  | [], L, t, A, G, hW, _, h => by
    rw [emit, Bool.and_eq_true] at h
    have h0 := pk_eq_zero (hW.symm.trans (Nat.eq_of_beq_eq_true h.1))
    exact ⟨A, G, h.2, fun _ h => h, fun _ h => .inl h, fun j hj h' => absurd (h0 j hj) h'⟩
  | _ :: F, L, t, A, G, hW, hw, h => by
    rw [emit] at h
    split at h
    · next h1 =>
      have h0 := pk_eq_zero (hW.symm.trans (Nat.eq_of_beq_eq_true h1))
      exact ⟨A, G, h, fun _ h => h, fun _ h => .inl h, fun j hj h' => absurd (h0 j hj) h'⟩
    · simp only [fN_eq, Bool.and_eq_true] at h
      obtain ⟨h1, h⟩ := h
      generalize ((((((W.shiftRight t).gcd x).mul 2).shiftRight b).sub 1).div c).mod c = v at h h1
      split at h
      · cases h
      · next r y e L' hd =>
        obtain ⟨r', hr', h⟩ := mk_spec (j := ⟨r, y, e⟩) h
        rw [drop_eq] at hd
        have hv : v < L.length := by
          by_contra H
          rw [List.drop_eq_nil_of_le (not_lt.mp H)] at hd
          cases hd
        obtain ⟨h2, h3⟩ := pk_drop v L hw hv.le
        have h1' : W >>> t % 2 ^ (b * v) = 0 := by
          have := Nat.eq_of_beq_eq_true h1
          change W >>> t % (1 <<< (b * v)) = 0 at this
          rwa [Nat.one_shiftLeft] at this
        rw [hW, h2] at h1'
        have h0 := pk_eq_zero h1'
        rw [← hW, hd] at h3
        have hmem : ∀ j ∈ (⟨r, y, e⟩ :: L' : List An), j ∈ L := fun j hj => List.mem_of_mem_drop (hd ▸ hj)
        have h4 : W >>> (t + b * v + b) = pk b w L' := by
          rw [add_assoc, Nat.shiftRight_add, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ (b * v), h3, Nat.shiftRight_eq_div_pow, pk,
            Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt (hw _ (hmem _ List.mem_cons_self)), add_zero]
        obtain ⟨A', G', h5, h6, h7, h8⟩ := emit_spec F L' _ _ _ h4 (fun j hj => hw j (hmem j (List.mem_cons_of_mem _ hj))) h
        refine ⟨A', G', h5, fun r hr => h6 r (List.mem_cons_of_mem _ hr), fun r hr => ?_, fun j hj hj' => ?_⟩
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

theorem news_spec {D : Ds} {N : List An} {S : Sp} {b c x : ℕ} {k : List Ra → Bool} {w : An → An → ℕ} : ∀ (P : List An) (A : List Ra) (G : ℕ),
    (∀ i ∈ P, Nat.land ((S.o.shiftLeft D.t).sub (Nat.xor (D.find S.o (Nat.lor S.n (i.r.n.mul S.o))) ((S.o.shiftLeft i.e).add S.e)))
      (S.o.shiftLeft D.t) = pk b (w i) N) → (∀ i ∈ P, ∀ j ∈ N, w i j < 2 ^ b) → news D N S b c x P A G k = true →
    ∃ A', k A' = true ∧ (∀ r ∈ A, r ∈ A') ∧ (∀ r ∈ A', r ∈ A ∨ ∃ i ∈ P, ∃ j ∈ N, IsNew i j r) ∧
      ∀ i ∈ P, ∀ j ∈ N, w i j ≠ 0 → ∃ r ∈ A', IsNew i j r
  | [], A, G, _, _, h => ⟨A, h, fun _ h => h, fun _ h => .inl h, fun _ h => absurd h List.not_mem_nil⟩
  | i :: P, A, G, hW, hw, h => by
    rw [news] at h
    obtain ⟨A₁, G₁, h1, h2, h3, h4⟩ := emit_spec (w := w i) N N 0 A G (by rw [Nat.shiftRight_zero]; exact hW i List.mem_cons_self)
      (hw i List.mem_cons_self) h
    obtain ⟨A₂, h5, h6, h7, h8⟩ := news_spec P A₁ G₁ (fun i hi => hW i (List.mem_cons_of_mem _ hi))
      (fun i hi => hw i (List.mem_cons_of_mem _ hi)) h1
    refine ⟨A₂, h5, fun r hr => h6 r (h2 r hr), fun r hr => ?_, List.forall_mem_cons.mpr ⟨fun j hj hj' => ?_, h8⟩⟩
    · rcases h7 r hr with h | ⟨i', hi', h⟩
      · rcases h3 r h with h | ⟨j, hj, h⟩
        · exact .inl h
        · exact .inr ⟨i, List.mem_cons_self, j, hj, h⟩
      · exact .inr ⟨i', List.mem_cons_of_mem _ hi', h⟩
    · obtain ⟨r, hr, h⟩ := h4 j hj hj'
      exact ⟨r, h6 r hr, h⟩

theorem push_spec {t : ℕ} {k : List Ra → Bool} : ∀ (L : List An) (A : List Ra), push t L A k = true →
    ∃ A', k A' = true ∧ ∀ r, r ∈ A' ↔ r ∈ A ∨ ∃ i ∈ L, r = ⟨i.r.p, i.r.s, i.r.n * 2 + t⟩
  | [], A, h => ⟨A, h, fun r => by simp⟩
  | ⟨⟨p, s, n⟩, _, _⟩ :: L, A, h => by
    rw [push, fN_eq] at h
    obtain ⟨A', h1, h2⟩ := push_spec L _ h
    refine ⟨A', h1, fun r => ?_⟩
    simp only [h2, List.mem_cons, or_and_right, exists_or, exists_eq_left]
    change (r = ⟨p, s, n * 2 + t⟩ ∨ _) ∨ _ ↔ _
    tauto

/-! ## Which rows vanish -/

theorem land_pow {x d : ℕ} (h : x < 2 ^ d) : x &&& 2 ^ d = 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases e : d = i
  · subst e; rw [Nat.testBit_lt_two_pow h]; rfl
  · simp [e]

/-- The digits of `Ds.find` for one number `v`. -/
def fnd (d : ℕ) (R : List Ra) (v : ℕ) : ℕ := pk (d + 1) (fun r => if r.n ||| v = v then 2 ^ d else 0) R

theorem fnd_eq {d v : ℕ} {R : List Ra} (hR : ∀ r ∈ R, r.n < 2 ^ d) (hv : v < 2 ^ d) :
    (2 ^ d * pk (d + 1) (fun _ => 1) R - ((pk (d + 1) Ra.n R ||| v * pk (d + 1) (fun _ => 1) R) - v * pk (d + 1) (fun _ => 1) R)) &&&
      2 ^ d * pk (d + 1) (fun _ => 1) R = fnd d R v := by
  have hd : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hle : ∀ r : Ra, v ≤ r.n ||| v := fun r => Nat.right_le_or
  have hlt : ∀ r ∈ R, r.n ||| v < 2 ^ d := fun r hr => Nat.or_lt_two_pow (hR r hr) hv
  rw [pk_mul, pk_mul, pk_lor (fun r hr => (hR r hr).trans hd) (fun _ _ => by omega), pk_sub (fun r _ => by simpa using hle r),
    pk_sub (fun r hr => by have := hlt r hr; simp only [mul_one]; omega), pk_land (fun _ _ => by omega) (fun _ _ => by omega)]
  refine pk_congr fun r hr => ?_
  simp only [mul_one]
  split
  · next h => rw [h]; simp
  · next h =>
    have h1 := hle r
    have h2 := hlt r hr
    have h3 : 2 ^ d - ((r.n ||| v) - v) < 2 ^ d := by omega
    exact land_pow h3

theorem fnd_lt {d v : ℕ} {R : List Ra} : fnd d R v < 2 ^ ((d + 1) * R.length) :=
  pk_lt fun r _ => by
    have hd : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    split <;> omega

theorem fnd_bit {d v k : ℕ} {R : List Ra} (hk : k < R.length) :
    (fnd d R v).testBit ((d + 1) * k + d) = true ↔ R[k].n ||| v = v := by
  rw [fnd, pk_testBit (by omega) fun r _ => ?_]
  · simp only [hk, exists_true_left]
    split <;> simp_all
  · have hd : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    split <;> omega

theorem fnd_bit' {d v j : ℕ} {R : List Ra} (h : (fnd d R v).testBit j = true) : ∃ k, ∃ hk : k < R.length, j = (d + 1) * k + d ∧
    R[k].n ||| v = v := by
  have hd : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hj := Nat.div_add_mod j (d + 1)
  rw [← hj, fnd, pk_testBit (Nat.mod_lt _ (by omega)) fun r _ => by split <;> omega] at h
  obtain ⟨hk, h⟩ := h
  split at h
  · next h1 =>
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact ⟨_, hk, hj.symm.trans (congrArg ((d + 1) * (j / (d + 1)) + ·) h.symm), h1⟩
  · simp at h

theorem find_outer {b H M O : ℕ} {L : List An} {v : An → ℕ} (hH : H < 2 ^ b) (hM : M < 2 ^ b) (hO : ∀ x ∈ L, O * v x < 2 ^ b)
    (h : ∀ x ∈ L, (M ||| O * v x) - O * v x ≤ H) :
    (H * pk b (fun _ => 1) L - ((M * pk b (fun _ => 1) L ||| O * pk b v L) - O * pk b v L)) &&& H * pk b (fun _ => 1) L =
      pk b (fun x => (H - ((M ||| O * v x) - O * v x)) &&& H) L := by
  rw [pk_mul, pk_mul, pk_mul, pk_lor, pk_sub, pk_sub, pk_land]
  · simp only [mul_one]
  · exact fun x _ => lt_of_le_of_lt (Nat.sub_le _ _) (by simpa using hH)
  · exact fun x _ => by simpa using hH
  · intro x hx; simpa using h x hx
  · exact fun x _ => Nat.right_le_or
  · exact fun x _ => by simpa using hM
  · exact hO

theorem find_eq {d : ℕ} {R : List Ra} {L : List An} {v : An → ℕ} (hR : ∀ r ∈ R, r.n < 2 ^ d) (hv : ∀ x ∈ L, v x < 2 ^ d) :
    Ds.find ⟨pk (d + 1) Ra.n R, pk (d + 1) (fun _ => 1) R, 2 ^ d * pk (d + 1) (fun _ => 1) R, (d + 1) * R.length⟩
      (pk ((d + 1) * R.length + 1) (fun _ => 1) L) (pk ((d + 1) * R.length + 1) v L) =
    pk ((d + 1) * R.length + 1) (fun x => fnd d R (v x)) L := by
  have hd : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hT : 2 ^ ((d + 1) * R.length) < 2 ^ ((d + 1) * R.length + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1 : 2 ^ d * pk (d + 1) (fun _ => 1) R < 2 ^ ((d + 1) * R.length) := by rw [pk_mul]; exact pk_lt fun _ _ => by omega
  have h2 : pk (d + 1) Ra.n R < 2 ^ ((d + 1) * R.length) := pk_lt fun r hr => (hR r hr).trans hd
  have h3 : ∀ x ∈ L, v x * pk (d + 1) (fun _ => 1) R < 2 ^ ((d + 1) * R.length) := fun x hx => by
    rw [pk_mul]; exact pk_lt fun _ _ => by have := hv x hx; omega
  have h4 : ∀ x ∈ L, (pk (d + 1) Ra.n R ||| v x * pk (d + 1) (fun _ => 1) R) - v x * pk (d + 1) (fun _ => 1) R ≤
      2 ^ d * pk (d + 1) (fun _ => 1) R := fun x hx => by
    have h5 := hv x hx
    rw [pk_mul, pk_mul, pk_lor (fun r hr => (hR r hr).trans hd) (fun _ _ => by omega), pk_sub (fun r _ => by simpa using Nat.right_le_or)]
    refine pk_mono fun r hr => ?_
    have := Nat.or_lt_two_pow (hR r hr) h5
    simp only [mul_one]; omega
  change (2 ^ d * pk (d + 1) (fun _ => 1) R * pk ((d + 1) * R.length + 1) (fun _ => 1) L - ((pk (d + 1) Ra.n R * pk ((d + 1) * R.length + 1) (fun _ => 1) L |||
    pk ((d + 1) * R.length + 1) v L * pk (d + 1) (fun _ => 1) R) - pk ((d + 1) * R.length + 1) v L * pk (d + 1) (fun _ => 1) R)) &&&
    2 ^ d * pk (d + 1) (fun _ => 1) R * pk ((d + 1) * R.length + 1) (fun _ => 1) L = _
  rw [mul_comm (pk ((d + 1) * R.length + 1) v L), find_outer (h1.trans hT) (h2.trans hT) (fun x hx => by rw [mul_comm]; exact (h3 x hx).trans hT)
    (fun x hx => by rw [mul_comm]; exact h4 x hx)]
  refine pk_congr fun x hx => ?_
  rw [← fnd_eq hR (hv x hx), mul_comm (v x)]

theorem two_pow_or {a b : ℕ} (h : a ≠ b) : 2 ^ a + 2 ^ b = 2 ^ a ||| 2 ^ b := by
  rcases lt_or_gt_of_ne h with h | h
  · have := Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num : 1 < 2) h) 1
    rw [mul_one] at this
    rw [add_comm, this, Nat.or_comm]
  · have := Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num : 1 < 2) h) 1
    rwa [mul_one] at this

/-- If only the rays at the places `e` and `e'` are found, then `fnd` is the sum of the two powers of 2. -/
theorem fnd_two {d v e e' : ℕ} {R : List Ra} (hne : e ≠ e') (h : ∀ k (hk : k < R.length), R[k].n ||| v = v ↔ (d + 1) * k + d = e ∨ (d + 1) * k + d = e')
    (he : ∃ k, k < R.length ∧ (d + 1) * k + d = e) (he' : ∃ k, k < R.length ∧ (d + 1) * k + d = e') : fnd d R v = 2 ^ e + 2 ^ e' := by
  rw [two_pow_or hne]
  refine Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.mpr ?_
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro hj
    obtain ⟨k, hk, rfl, h1⟩ := fnd_bit' hj
    exact ((h k hk).mp h1).imp Eq.symm Eq.symm
  · rintro (rfl | rfl)
    · obtain ⟨k, hk, rfl⟩ := he; exact (fnd_bit hk).mpr ((h k hk).mpr (.inl rfl))
    · obtain ⟨k, hk, rfl⟩ := he'; exact (fnd_bit hk).mpr ((h k hk).mpr (.inr rfl))

/-! ## Coordinates -/

theorem digits_lor (p q : V6 → Bool) : ∀ K, digits p K ||| digits q K = digits (fun h => p h || q h) K
  | [] => by simp [digits]
  | h :: K => by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [digits, digits, digits, ← digits_lor p q K]
    cases i <;> simp [Nat.testBit_or, Nat.testBit_bit_succ]

theorem digits_lt (p : V6 → Bool) : ∀ K, digits p K < 2 ^ K.length
  | [] => by simp [digits]
  | h :: K => by
    have := digits_lt p K
    rw [digits, Nat.bit_val, List.length_cons, pow_succ]
    cases p h <;> simp <;> omega

theorem digits_sub {p q : V6 → Bool} {K : List V6} : digits p K ||| digits q K = digits q K ↔ ∀ h ∈ K, p h = true → q h = true := by
  rw [digits_lor, digits_inj]
  refine forall₂_congr fun h _ => ?_
  cases p h <;> cases q h <;> simp

/-- The coordinates of a ray, and minus their sum. -/
def crd (r : Ra) (i : ℕ) : ℤ := (dg r.p i : ℤ) - 2 ^ 60
/-- The ray as a vector. -/
def rv (r : Ra) : V6 := ⟨crd r 0, crd r 1, crd r 2, crd r 3, crd r 4, crd r 5⟩
/-- The binary digits that say which rows do not vanish. -/
def nz (K : List V6) (v : V6) : ℕ := digits (fun h => decide (h.dot v ≠ 0)) K

theorem nz_lt (K : List V6) (v : V6) : nz K v < 2 ^ K.length := digits_lt _ _

theorem nz_sub {K : List V6} {u v : V6} : nz K u ||| nz K v = nz K v ↔ Below (forms K) v.vec u.vec := by
  rw [nz, nz, digits_sub, below_forms]
  refine forall₂_congr fun h _ => ?_
  simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
  exact not_imp_not

/-- The numbers of a ray are correct. -/
structure GR (K : List V6) (r : Ra) : Prop where
  lt : r.p < 2 ^ 1344
  dig : ∀ i < 7, dg r.p i < 2 ^ 62
  sum : crd r 0 + crd r 1 + crd r 2 + crd r 3 + crd r 4 + crd r 5 + crd r 6 = 0
  s : |crd r 0| + |crd r 1| + |crd r 2| + |crd r 3| + |crd r 4| + |crd r 5| ≤ r.s
  n : r.n = nz K (rv r)

def vecs (R : List Ra) : Set (Fin 6 → ℝ) := {x | ∃ r ∈ R, (rv r).vec = x}

/-- The rays generate the cone. -/
structure GoodK (K : List V6) (R : List Ra) : Prop where
  gen : Generates (forms K) (vecs R)
  good : ∀ r ∈ R, GR K r

set_option exponentiation.threshold 3000

theorem dg_def (p i : ℕ) : dg p i = p / 2 ^ (192 * i) % 2 ^ 192 := by
  change p >>> (192 * i) % 2 ^ 192 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem expand {p : ℕ} (h : p < 2 ^ 1344) : p = dg p 0 + 2 ^ 192 * (dg p 1 + 2 ^ 192 * (dg p 2 + 2 ^ 192 * (dg p 3 + 2 ^ 192 * (dg p 4 +
    2 ^ 192 * (dg p 5 + 2 ^ 192 * dg p 6))))) := by
  have step : ∀ i, p / 2 ^ (192 * i) = dg p i + 2 ^ 192 * (p / 2 ^ (192 * (i + 1))) := fun i => by
    rw [dg_def, Nat.mul_succ, pow_add, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ _).symm
  have h7 : p / 2 ^ (192 * 7) = 0 := Nat.div_eq_of_lt h
  have h0 := step 0
  rw [Nat.mul_zero, pow_zero, Nat.div_one] at h0
  have h6 := step 6
  rw [h7, Nat.mul_zero, add_zero] at h6
  rw [← h6, ← step 5, ← step 4, ← step 3, ← step 2, ← step 1]
  exact h0

theorem off_eq : off = 2 ^ 60 + 2 ^ 192 * (2 ^ 60 + 2 ^ 192 * (2 ^ 60 + 2 ^ 192 * (2 ^ 60 + 2 ^ 192 * (2 ^ 60 + 2 ^ 192 * (2 ^ 60 +
    2 ^ 192 * 2 ^ 60))))) := by decide +kernel

theorem top_dg : ∀ i < 7, dg top i = 2 ^ 62 - 1 := by decide +kernel

theorem of_top {p : ℕ} (h : p ||| top = top) : p < 2 ^ 1344 ∧ ∀ i < 7, dg p i < 2 ^ 62 := by
  have h1 : p ≤ top := h ▸ Nat.left_le_or
  refine ⟨h1.trans_lt (by decide +kernel), fun i hi => ?_⟩
  have h2 : dg p i ||| dg top i = dg top i := by
    change p >>> (192 * i) % 2 ^ 192 ||| top >>> (192 * i) % 2 ^ 192 = top >>> (192 * i) % 2 ^ 192
    rw [← Nat.or_mod_two_pow, ← Nat.shiftRight_or_distrib, h]
  have h3 : dg p i ≤ dg top i := h2 ▸ Nat.left_le_or
  rw [top_dg i hi] at h3
  omega

/-- Seven digits. -/
def z7 (a b c d e f g : ℤ) : ℤ := a + 2 ^ 192 * (b + 2 ^ 192 * (c + 2 ^ 192 * (d + 2 ^ 192 * (e + 2 ^ 192 * (f + 2 ^ 192 * g)))))

theorem p_eq {r : Ra} (h : r.p < 2 ^ 1344) : (r.p : ℤ) = z7 (crd r 0) (crd r 1) (crd r 2) (crd r 3) (crd r 4) (crd r 5) (crd r 6) + off := by
  have h1 := congrArg (Nat.cast (R := ℤ)) (expand h)
  rw [h1, off_eq]
  simp only [z7, crd]; push_cast; ring

theorem z_step {a b : ℤ} (h : |a| < 2 ^ 191) (e : a + 2 ^ 192 * b = 0) : a = 0 ∧ b = 0 := by
  rw [abs_lt] at h; constructor <;> omega

theorem z7_zero {a b c d e f g : ℤ} (h0 : |a| < 2 ^ 191) (h1 : |b| < 2 ^ 191) (h2 : |c| < 2 ^ 191) (h3 : |d| < 2 ^ 191) (h4 : |e| < 2 ^ 191)
    (h5 : |f| < 2 ^ 191) (h : z7 a b c d e f g = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 := by
  obtain ⟨ha, h⟩ := z_step h0 h
  obtain ⟨hb, h⟩ := z_step h1 h
  obtain ⟨hc, h⟩ := z_step h2 h
  obtain ⟨hd, h⟩ := z_step h3 h
  obtain ⟨he, h⟩ := z_step h4 h
  obtain ⟨hf, h⟩ := z_step h5 h
  exact ⟨ha, hb, hc, hd, he, hf, h⟩

theorem new_bound {g : ℕ} {x y a b c : ℤ} {s : ℤ} (hg : g ≤ 2 ^ 120) (hc : |c| ≤ 2 ^ 62) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : y * |a| + x * |b| ≤ s) (hs : s ≤ 2 ^ 180) : |g * c - (y * a + x * b)| < 2 ^ 191 := by
  have h1 : |(g : ℤ) * c| ≤ 2 ^ 120 * 2 ^ 62 := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast hg) hc (abs_nonneg _) (by norm_num)
  have h2 := abs_sub ((g : ℤ) * c) (y * a + x * b)
  have h3 := abs_add_le (y * a) (x * b)
  rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy] at h3
  norm_num at *
  linarith

theorem crd_abs {K : List V6} {r : Ra} (h : GR K r) {i : ℕ} (hi : i < 7) : |crd r i| ≤ 2 ^ 62 := by
  have := h.dig i hi
  rw [abs_le, crd]; constructor <;> omega

/-- The new ray is a positive multiple of a combination of the old ones. -/
theorem IsNew.spec {K : List V6} {i j : An} {r : Ra} (h : IsNew i j r) (hi : GR K i.r) (hj : GR K j.r) : ∃ g : ℕ, 0 < g ∧
    (∀ k < 6, (g : ℤ) * crd r k = j.x * crd i.r k + i.x * crd j.r k) ∧ r.p < 2 ^ 1344 ∧ (∀ i < 7, dg r.p i < 2 ^ 62) ∧
    crd r 0 + crd r 1 + crd r 2 + crd r 3 + crd r 4 + crd r 5 + crd r 6 = 0 ∧
    |crd r 0| + |crd r 1| + |crd r 2| + |crd r 3| + |crd r 4| + |crd r 5| ≤ r.s ∧ r.n = (i.r.n ||| j.r.n) * 2 := by
  obtain ⟨g, h0, hg, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨h6, h7⟩ := of_top h2
  have hc : ∀ k < 7, |crd r k| ≤ 2 ^ 62 := fun k hk => by have := h7 k hk; rw [abs_le, crd]; constructor <;> omega
  have e := congrArg (Nat.cast (R := ℤ)) h1
  push_cast at e
  rw [p_eq h6, p_eq hi.lt, p_eq hj.lt] at e
  have hx : (0 : ℤ) ≤ i.x := by positivity
  have hy : (0 : ℤ) ≤ j.x := by positivity
  have hs : (j.x * i.r.s + i.x * j.r.s : ℤ) ≤ 2 ^ 180 := by exact_mod_cast h3
  have hS : ∀ k < 6, (j.x : ℤ) * |crd i.r k| + i.x * |crd j.r k| ≤ j.x * i.r.s + i.x * j.r.s := fun k hk => by
    have a := hi.s; have b := hj.s
    have a' : |crd i.r k| ≤ i.r.s := by
      interval_cases k <;> linarith [abs_nonneg (crd i.r 0), abs_nonneg (crd i.r 1), abs_nonneg (crd i.r 2), abs_nonneg (crd i.r 3),
        abs_nonneg (crd i.r 4), abs_nonneg (crd i.r 5)]
    have b' : |crd j.r k| ≤ j.r.s := by
      interval_cases k <;> linarith [abs_nonneg (crd j.r 0), abs_nonneg (crd j.r 1), abs_nonneg (crd j.r 2), abs_nonneg (crd j.r 3),
        abs_nonneg (crd j.r 4), abs_nonneg (crd j.r 5)]
    exact add_le_add (mul_le_mul_of_nonneg_left a' hy) (mul_le_mul_of_nonneg_left b' hx)
  have B := fun k (hk : k < 6) => new_bound hg (hc k (by omega)) hx hy (hS k hk) hs
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := z7_zero (B 0 (by omega)) (B 1 (by omega)) (B 2 (by omega)) (B 3 (by omega)) (B 4 (by omega)) (B 5 (by omega))
    (g := g * crd r 6 - (j.x * crd i.r 6 + i.x * crd j.r 6)) (by simp only [z7] at e ⊢; linear_combination e)
  have E : ∀ k < 6, (g : ℤ) * crd r k = j.x * crd i.r k + i.x * crd j.r k := fun k hk => by
    interval_cases k <;> linarith
  have h0' : (0 : ℤ) < g := by exact_mod_cast h0
  refine ⟨g, h0, E, h6, h7, ?_, ?_, h5⟩
  · have := hi.sum; have := hj.sum
    refine (mul_eq_zero.mp (?_ : (g : ℤ) * _ = 0)).resolve_left h0'.ne'
    linear_combination e0 + e1 + e2 + e3 + e4 + e5 + e6 + (j.x : ℤ) * hi.sum + (i.x : ℤ) * hj.sum
  · have A : ∀ k < 6, (g : ℤ) * |crd r k| ≤ j.x * |crd i.r k| + i.x * |crd j.r k| := fun k hk => by
      rw [← abs_of_pos h0', ← abs_mul, E k hk]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg hy]
    have h8 : (|crd r 0| + |crd r 1| + |crd r 2| + |crd r 3| + |crd r 4| + |crd r 5|) * g ≤ ((j.x * i.r.s + i.x * j.r.s : ℕ) : ℤ) := by
      push_cast
      linarith [A 0 (by omega), A 1 (by omega), A 2 (by omega), A 3 (by omega), A 4 (by omega), A 5 (by omega),
        mul_le_mul_of_nonneg_left hi.s hy, mul_le_mul_of_nonneg_left hj.s hx]
    rw [h4]
    push_cast at h8 ⊢
    exact (Int.le_ediv_iff_mul_le h0').mpr h8

end NearSept.Kernel
