module

public import MathlibSubset
public import MinimalityExtra.FamilyDomainCheck

/-!
# The checker for the region of the symmetric Noperts is correct

`FamilyDomainCheck.lean` has the definitions.  `check_sound`: If a tree passes the test, then every point `x, z, m` of the box that satisfies the
inequalities `Cond` has its parameters `rowP / rowS`, `rowQ / rowS`, `rowR / rowS` in one of the cubes.
-/

@[expose] public section

namespace NearSept.Domain

@[simp] theorem fN_eq (n : Nat) (k : Nat → Bool) : fN n k = k n := by cases n <;> rfl
@[simp] theorem fI_eq (n : Int) (k : Int → Bool) : fI n k = k n := by cases n <;> simp [fI]
@[simp] theorem V5.force_eq (u : V5) (k : V5 → Bool) : u.force k = k u := by simp [V5.force]
@[simp] theorem T3.force_eq (u : T3 V5) (k : T3 V5 → Bool) : u.force k = k u := by simp [T3.force]
@[simp] theorem Poly.force_eq (u : Poly) (k : Poly → Bool) : u.force k = k u := by simp [Poly.force]

/-! ## Signs -/

/-- `0 < t`, or `0 ≤ t`. -/
def Sg (st : Bool) (t : ℝ) : Prop := if st then 0 < t else 0 ≤ t

theorem sg_sound {st : Bool} {n : Int} (h : sg st n = true) : Sg st (n : ℝ) := by
  cases st <;> simp [sg, Sg] at h ⊢ <;> exact h

theorem lt_sound {st : Bool} {n p : Nat} (h : lt st n p = true) : Sg st ((p : ℝ) - n) := by
  cases st
  · exact sub_nonneg.2 (Nat.cast_le.2 (Nat.le_of_ble_eq_true h))
  · exact sub_pos.2 (Nat.cast_lt.2 (Nat.blt_eq ▸ (h : n.blt p = true)))

theorem Sg.mix {st : Bool} {a b s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha : Sg st a) (hb : Sg st b) : Sg st ((1 - s) * a + s * b) := by
  cases st
  · simp only [Sg, Bool.false_eq_true, ite_false] at *
    have := sub_nonneg.2 h1
    positivity
  · simp only [Sg, ite_true] at *
    rcases h0.eq_or_lt with rfl | h0
    · simpa using ha
    · have := mul_nonneg (sub_nonneg.2 h1) ha.le
      have := mul_pos h0 hb
      linarith

theorem Sg.of_mul {st : Bool} {a c : ℝ} (hc : 0 < c) (h : Sg st (c * a)) : Sg st a := by
  cases st
  · simp only [Sg, Bool.false_eq_true, ite_false] at *
    exact nonneg_of_mul_nonneg_right h hc
  · simp only [Sg, ite_true] at *
    exact pos_of_mul_pos_right h hc.le

/-- A point of an interval. -/
theorem exists_ratio {l h X : ℝ} (hlh : l < h) (h0 : l ≤ X) (h1 : X ≤ h) : ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ X = l + s * (h - l) := by
  have hd := sub_pos.2 hlh
  exact ⟨(X - l) / (h - l), div_nonneg (sub_nonneg.2 h0) hd.le, (div_le_one hd).2 (by linarith), by field_simp; ring⟩

/-- An affine function on an interval. -/
theorem affine {st : Bool} {c₀ c₁ l h X : ℝ} (hlh : l < h) (h0 : l ≤ X) (h1 : X ≤ h) (ha : Sg st (c₀ + c₁ * l)) (hb : Sg st (c₀ + c₁ * h)) :
    Sg st (c₀ + c₁ * X) := by
  obtain ⟨s, s0, s1, rfl⟩ := exists_ratio hlh h0 h1
  have := Sg.mix s0 s1 ha hb
  convert this using 1; ring

/-- A polynomial of degree 2 on an interval. -/
theorem quad {st : Bool} {c₀ c₁ c₂ l h x : ℝ} (hlh : l < h) (h0 : l ≤ 65536 * x) (h1 : 65536 * x ≤ h)
    (ha : Sg st (8589934592 * c₀ + 65536 * (2 * l) * c₁ + 2 * l ^ 2 * c₂))
    (hb : Sg st (8589934592 * c₀ + 65536 * (l + h) * c₁ + 2 * l * h * c₂))
    (hc : Sg st (8589934592 * c₀ + 65536 * (2 * h) * c₁ + 2 * h ^ 2 * c₂)) : Sg st (c₀ + c₁ * x + c₂ * x ^ 2) := by
  obtain ⟨s, s0, s1, e⟩ := exists_ratio hlh h0 h1
  have := (Sg.mix s0 s1 (Sg.mix s0 s1 ha hb) (Sg.mix s0 s1 hb hc))
  refine Sg.of_mul (c := 8589934592) (by norm_num) ?_
  have e2 : x = (l + s * (h - l)) / 65536 := by rw [← e]; ring
  convert this using 1
  rw [e2]; ring

/-- A polynomial of degree 4 on an interval. -/
theorem quart {st : Bool} {c₀ c₁ c₂ c₃ c₄ l h x : ℝ} (hlh : l < h) (h0 : l ≤ 65536 * x) (h1 : 65536 * x ≤ h)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ) (hf : ∀ a b c d, f a b c d = c₀ * 221360928884514619392 + c₁ * (844424930131968 * a) + c₂ * (8589934592 * b) +
      c₃ * (196608 * c) + c₄ * (12 * d))
    (b0 : Sg st (f (4 * l) (6 * l ^ 2) (4 * l ^ 3) (l ^ 4)))
    (b1 : Sg st (f (3 * l + h) (3 * l ^ 2 + 3 * l * h) (l ^ 3 + 3 * l ^ 2 * h) (l ^ 3 * h)))
    (b2 : Sg st (f (2 * l + 2 * h) (l ^ 2 + 4 * l * h + h ^ 2) (2 * l ^ 2 * h + 2 * l * h ^ 2) (l ^ 2 * h ^ 2)))
    (b3 : Sg st (f (l + 3 * h) (3 * l * h + 3 * h ^ 2) (3 * l * h ^ 2 + h ^ 3) (l * h ^ 3)))
    (b4 : Sg st (f (4 * h) (6 * h ^ 2) (4 * h ^ 3) (h ^ 4))) : Sg st (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4) := by
  obtain ⟨s, s0, s1, e⟩ := exists_ratio hlh h0 h1
  have m {a b : ℝ} (ha : Sg st a) (hb : Sg st b) := Sg.mix s0 s1 ha hb
  have := m (m (m (m b0 b1) (m b1 b2)) (m (m b1 b2) (m b2 b3))) (m (m (m b1 b2) (m b2 b3)) (m (m b2 b3) (m b3 b4)))
  refine Sg.of_mul (c := 221360928884514619392) (by norm_num) ?_
  have e2 : x = (l + s * (h - l)) / 65536 := by rw [← e]; ring
  convert this using 1
  simp only [hf]
  rw [e2]; ring

/-! ## Polynomials -/

def V5.ev (u : V5) (m : ℝ) : ℝ := u.a + u.b * m + u.c * m ^ 2 + u.d * m ^ 3 + u.e * m ^ 4
def T3.ev (P : T3 V5) (z m : ℝ) : ℝ := P.a.ev m + P.b.ev m * z + P.c.ev m * z ^ 2
def Poly.ev (P : Poly) (x z m : ℝ) : ℝ := P.a.ev z m + P.b.ev z m * x + P.c.ev z m * x ^ 2

theorem V5.lin_ev (p q r : Nat) (u v w : V5) (m : ℝ) : (V5.lin p u q v r w).ev m = p * u.ev m + q * v.ev m + r * w.ev m := by
  simp only [V5.lin, V5.ev, Nat.add_eq, Nat.mul_eq]; push_cast; ring

theorem T3.lin_ev (p q r : Nat) (u v w : T3 V5) (z m : ℝ) :
    (T3.lin p u q v r w).ev z m = p * u.ev z m + q * v.ev z m + r * w.ev z m := by
  simp only [T3.lin, T3.ev, V5.lin_ev]; ring

theorem Poly.lin_ev (p q r : Nat) (u v w : Poly) (x z m : ℝ) :
    (Poly.lin p u q v r w).ev x z m = p * u.ev x z m + q * v.ev x z m + r * w.ev x z m := by
  simp only [Poly.lin, Poly.ev, T3.lin_ev]; ring

theorem okM_sound {st : Bool} {l h : Nat} {P N : V5} (H : wM l h (fun w => okM st w P N) = true) (hlh : l < h) {m : ℝ}
    (h0 : l ≤ 65536 * m) (h1 : 65536 * m ≤ h) : Sg st (P.ev m - N.ev m) := by
  simp only [wM, okM, V5.force_eq, Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩ := H
  have b0 := lt_sound b0; have b1 := lt_sound b1; have b2 := lt_sound b2; have b3 := lt_sound b3; have b4 := lt_sound b4
  simp only [V5.dot, Nat.add_eq, Nat.mul_eq] at b0 b1 b2 b3 b4
  push_cast at b0 b1 b2 b3 b4
  have := quart (c₀ := P.a - N.a) (c₁ := P.b - N.b) (c₂ := P.c - N.c) (c₃ := P.d - N.d) (c₄ := P.e - N.e) (Nat.cast_lt.2 hlh) h0 h1 _
    (fun _ _ _ _ => rfl) (by convert b0 using 1; ring) (by convert b1 using 1; ring) (by convert b2 using 1; ring) (by convert b3 using 1; ring)
    (by convert b4 using 1; ring)
  convert this using 1
  simp only [V5.ev]; ring

/-- `wM` hands over its numbers. -/
theorem wM_eq (l h : Nat) : ∃ w, ∀ k, wM l h k = k w := ⟨_, fun k => by simp only [wM, V5.force_eq]; rfl⟩

theorem okZ_sound {st : Bool} {l h l' h' : Nat} {P N : T3 V5} (H : wQ l h (fun v => wM l' h' fun w => okZ st v w P N) = true) (hlh : l < h)
    (hlh' : l' < h') {z m : ℝ} (h0 : l ≤ 65536 * z) (h1 : 65536 * z ≤ h) (h0' : l' ≤ 65536 * m) (h1' : 65536 * m ≤ h') : Sg st (P.ev z m - N.ev z m) := by
  obtain ⟨w, hw⟩ := wM_eq l' h'
  simp only [wQ, okZ, fN_eq, T3.force_eq, hw, Bool.and_eq_true] at H
  obtain ⟨⟨a, b⟩, c⟩ := H
  rw [← hw fun w => okM st w _ _] at a b c
  have a := okM_sound a hlh' h0' h1'
  have b := okM_sound b hlh' h0' h1'
  have c := okM_sound c hlh' h0' h1'
  rw [V5.lin_ev, V5.lin_ev] at a b c
  push_cast at a b c
  have := quad (c₀ := P.a.ev m - N.a.ev m) (c₁ := P.b.ev m - N.b.ev m) (c₂ := P.c.ev m - N.c.ev m) (Nat.cast_lt.2 hlh) h0 h1
    (by convert a using 1; ring) (by convert b using 1; ring) (by convert c using 1; ring)
  convert this using 1
  simp only [T3.ev]; ring

theorem wQ_eq (l h : Nat) : ∃ w, ∀ k, wQ l h k = k w := ⟨_, fun k => by simp only [wQ, fN_eq]; rfl⟩

/-- The point lies in the box. -/
structure Bx.Has (B : Bx) (x z m : ℝ) : Prop where
  x₀ : B.x₀ ≤ 65536 * x
  x₁ : 65536 * x ≤ B.x₁
  z₀ : B.z₀ ≤ 65536 * z
  z₁ : 65536 * z ≤ B.z₁
  m₀ : B.m₀ ≤ 65536 * m
  m₁ : 65536 * m ≤ B.m₁

/-- The box has inner points. -/
def Bx.Fat (B : Bx) : Prop := B.x₀ < B.x₁ ∧ B.z₀ < B.z₁ ∧ B.m₀ < B.m₁

theorem Poly.ok_sound {P N : Poly} {st : Bool} {B : Bx} (H : P.ok N st B = true) (hB : B.Fat) {x z m : ℝ} (h : B.Has x z m) :
    Sg st (P.ev x z m - N.ev x z m) := by
  obtain ⟨w, hw⟩ := wM_eq B.m₀ B.m₁
  obtain ⟨v, hv⟩ := wQ_eq B.z₀ B.z₁
  simp only [Poly.ok, Poly.force_eq, hv, hw] at H
  simp only [wQ, fN_eq, Bool.and_eq_true] at H
  obtain ⟨⟨a, b⟩, c⟩ := H
  have key : ∀ Q M : T3 V5, okZ st v w Q M = true → Sg st (Q.ev z m - M.ev z m) := fun Q M hQ =>
    okZ_sound (by rw [hv]; rw [hw]; exact hQ) hB.2.1 hB.2.2 h.z₀ h.z₁ h.m₀ h.m₁
  have a := key _ _ a
  have b := key _ _ b
  have c := key _ _ c
  rw [T3.lin_ev, T3.lin_ev] at a b c
  push_cast at a b c
  have := quad (c₀ := P.a.ev z m - N.a.ev z m) (c₁ := P.b.ev z m - N.b.ev z m) (c₂ := P.c.ev z m - N.c.ev z m) (Nat.cast_lt.2 hB.1) h.x₀ h.x₁
    (by convert a using 1; ring) (by convert b using 1; ring) (by convert c using 1; ring)
  convert this using 1
  simp only [Poly.ev]; ring

/-! ## The parameters -/

def V4.ev (u : V4) (x z m : ℝ) : ℝ := u.a * -m + u.b + u.c * (2 * x - z * m) + u.d * (z + x * (1 - m))

theorem V4.lin_ev (p q : Int) (u v : V4) (x z m : ℝ) : (V4.lin p u q v).ev x z m = p * u.ev x z m + q * v.ev x z m := by
  simp only [V4.lin, V4.ev]; push_cast; ring

theorem corners_sound (B : Bx) : ∃ C, (∀ k, corners B k = k C) ∧ ∀ (u : V4) (st : Bool), u.ok st C = true → ∀ F : ℝ → ℝ → ℝ → ℝ,
    (∀ X Z M, F X Z M = u.a * -(65536 * M) + u.b * 4294967296 + u.c * (131072 * X - Z * M) + u.d * (65536 * (Z + X) - X * M)) →
    (Sg st (F B.x₀ B.z₀ B.m₀) ∧ Sg st (F B.x₀ B.z₀ B.m₁) ∧ Sg st (F B.x₀ B.z₁ B.m₀) ∧ Sg st (F B.x₀ B.z₁ B.m₁)) ∧
    Sg st (F B.x₁ B.z₀ B.m₀) ∧ Sg st (F B.x₁ B.z₀ B.m₁) ∧ Sg st (F B.x₁ B.z₁ B.m₀) ∧ Sg st (F B.x₁ B.z₁ B.m₁) := by
  refine ⟨_, fun k => by simp only [corners, corner, fI_eq]; rfl, fun u st H F hF => ?_⟩
  simp only [V4.ok, fI_eq, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at H
  obtain ⟨a, b, c, d, e, f, g, i⟩ := H
  have a := sg_sound a; have b := sg_sound b; have c := sg_sound c; have d := sg_sound d
  have e := sg_sound e; have f := sg_sound f; have g := sg_sound g; have i := sg_sound i
  simp only [V4.dot] at a b c d e f g i
  push_cast at a b c d e f g i
  simp only [hF]
  exact ⟨⟨a, b, c, d⟩, e, f, g, i⟩

/-- The list of the corners. -/
noncomputable def Bx.cs (B : Bx) : List V4 := (corners_sound B).choose

theorem corners_eq (B : Bx) (k : List V4 → Bool) : corners B k = k B.cs := (corners_sound B).choose_spec.1 k

theorem V4.ok_sound {u : V4} {st : Bool} {B : Bx} (H : u.ok st B.cs = true) (hB : B.Fat) {x z m : ℝ} (h : B.Has x z m) : Sg st (u.ev x z m) := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℝ → ℝ, ∀ X Z M, F X Z M = u.a * -(65536 * M) + u.b * 4294967296 + u.c * (131072 * X - Z * M) +
    u.d * (65536 * (Z + X) - X * M) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨⟨a, b, c, d⟩, e, f, g, i⟩ := (corners_sound B).choose_spec.2 u st H F hF
  have hx := Nat.cast_lt (α := ℝ).2 hB.1
  have hz := Nat.cast_lt (α := ℝ).2 hB.2.1
  have hm := Nat.cast_lt (α := ℝ).2 hB.2.2
  have hM : ∀ X Z, Sg st (F X Z B.m₀) → Sg st (F X Z B.m₁) → Sg st (F X Z (65536 * m)) := fun X Z p q => by
    have E : ∀ M, F X Z M = (u.b * 4294967296 + u.c * (131072 * X) + u.d * (65536 * (Z + X))) +
      (-(65536 * u.a) - u.c * Z - u.d * X) * M := fun M => by rw [hF]; ring
    rw [E] at p q ⊢
    exact affine hm h.m₀ h.m₁ p q
  have hZ : ∀ X, Sg st (F X B.z₀ (65536 * m)) → Sg st (F X B.z₁ (65536 * m)) → Sg st (F X (65536 * z) (65536 * m)) := fun X p q => by
    have E : ∀ Z, F X Z (65536 * m) = (u.a * -(65536 * (65536 * m)) + u.b * 4294967296 + u.c * (131072 * X) +
      u.d * (65536 * X - X * (65536 * m))) + (65536 * u.d - u.c * (65536 * m)) * Z := fun Z => by rw [hF]; ring
    rw [E] at p q ⊢
    exact affine hz h.z₀ h.z₁ p q
  have hX : Sg st (F (65536 * x) (65536 * z) (65536 * m)) := by
    have p := hZ _ (hM _ _ a b) (hM _ _ c d)
    have q := hZ _ (hM _ _ e f) (hM _ _ g i)
    have E : ∀ X, F X (65536 * z) (65536 * m) = (u.a * -(65536 * (65536 * m)) + u.b * 4294967296 - u.c * (65536 * z * (65536 * m)) +
      u.d * (65536 * (65536 * z))) + (131072 * u.c + u.d * (65536 - 65536 * m)) * X := fun X => by rw [hF]; ring
    rw [E] at p q ⊢
    exact affine hx h.x₀ h.x₁ p q
  refine Sg.of_mul (c := 4294967296) (by norm_num) ?_
  convert hX using 1
  rw [hF, V4.ev]; ring

/-- The point lies in the cube. -/
def Cb.Mem (c : Cb) (p : Fin 3 → ℝ) : Prop := |p 0 - c.x| ≤ c.h ∧ |p 1 - c.y| ≤ c.h ∧ |p 2 - c.z| ≤ c.h

structure Rg.Has (R : Rg) (p : Fin 3 → ℝ) : Prop where
  x₀ : R.x₀ ≤ 256 * p 0
  x₁ : 256 * p 0 ≤ R.x₁
  y₀ : R.y₀ ≤ 256 * p 1
  y₁ : 256 * p 1 ≤ R.y₁
  z₀ : R.z₀ ≤ 256 * p 2
  z₁ : 256 * p 2 ≤ R.z₁

/-- The parameters of the member of the family. -/
noncomputable def par (x z m : ℝ) : Fin 3 → ℝ :=
  ![rowP.ev x z m / rowS.ev x z m, rowQ.ev x z m / rowS.ev x z m, rowR.ev x z m / rowS.ev x z m]

theorem rangeOK_sound {B : Bx} {R : Rg} (H : rangeOK B.cs R = true) (hB : B.Fat) {x z m : ℝ} (h : B.Has x z m) :
    0 < rowS.ev x z m ∧ R.Has (par x z m) := by
  simp only [rangeOK, Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨⟨⟨s, a⟩, b⟩, c⟩, d⟩, e⟩, f⟩ := H
  have s : 0 < rowS.ev x z m := V4.ok_sound s hB h
  have a := V4.ok_sound a hB h; have b := V4.ok_sound b hB h; have c := V4.ok_sound c hB h
  have d := V4.ok_sound d hB h; have e := V4.ok_sound e hB h; have f := V4.ok_sound f hB h
  simp only [Sg, V4.lin_ev, Bool.false_eq_true, ite_false] at a b c d e f
  push_cast at a b c d e f
  refine ⟨s, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> simp only [par, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> rw [← mul_div_assoc]
  · rw [le_div_iff₀ s]; linarith
  · rw [div_le_iff₀ s]; linarith
  · rw [le_div_iff₀ s]; linarith
  · rw [div_le_iff₀ s]; linarith
  · rw [le_div_iff₀ s]; linarith
  · rw [div_le_iff₀ s]; linarith

theorem Cb.has_sound {c : Cb} {R : Rg} (H : c.has R = true) {p : Fin 3 → ℝ} (h : R.Has p) : c.Mem p := by
  simp only [Cb.has, Bool.and_eq_true, decide_eq_true_eq] at H
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := H
  have a := Int.cast_le (R := ℝ).2 a; have b := Int.cast_le (R := ℝ).2 b; have c := Int.cast_le (R := ℝ).2 c
  have d := Int.cast_le (R := ℝ).2 d; have e := Int.cast_le (R := ℝ).2 e; have f := Int.cast_le (R := ℝ).2 f
  push_cast at a b c d e f
  have := h.x₀; have := h.x₁; have := h.y₀; have := h.y₁; have := h.z₀; have := h.z₁
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith

theorem Cb.cut_sound {c : Cb} {R : Rg} {q : Rg × Rg} (H : c.cut R = some q) {p : Fin 3 → ℝ} (h : R.Has p) : q.1.Has p ∨ q.2.Has p := by
  obtain ⟨a, b, c', d, e, f⟩ := h
  simp only [Cb.cut] at H
  split_ifs at H <;> obtain rfl := Option.some.inj H
  · exact (le_total (256 * p 0) _).imp (fun k => ⟨a, k, c', d, e, f⟩) fun k => ⟨k, b, c', d, e, f⟩
  · exact (le_total (256 * p 0) _).imp (fun k => ⟨a, k, c', d, e, f⟩) fun k => ⟨k, b, c', d, e, f⟩
  · exact (le_total (256 * p 1) _).imp (fun k => ⟨a, b, c', k, e, f⟩) fun k => ⟨a, b, k, d, e, f⟩
  · exact (le_total (256 * p 1) _).imp (fun k => ⟨a, b, c', k, e, f⟩) fun k => ⟨a, b, k, d, e, f⟩
  · exact (le_total (256 * p 2) _).imp (fun k => ⟨a, b, c', d, e, k⟩) fun k => ⟨a, b, c', d, k, f⟩
  · exact (le_total (256 * p 2) _).imp (fun k => ⟨a, b, c', d, e, k⟩) fun k => ⟨a, b, c', d, k, f⟩

theorem meeting_sound {R : Rg} : ∀ (L S : List Cb) (k : List Cb → Bool), meeting R L S k = true → ∃ T, (∀ c ∈ T, c ∈ L ∨ c ∈ S) ∧ k T = true
  | [], S, _, H => ⟨S, fun _ => Or.inr, H⟩
  | c :: L, S, k, H => by
    rw [meeting] at H
    cases hc : c.meets R <;> rw [hc] at H
    · obtain ⟨T, hT, h⟩ := meeting_sound L S k H
      exact ⟨T, fun d hd => (hT d hd).imp_left (List.mem_cons_of_mem _), h⟩
    · obtain ⟨T, hT, h⟩ := meeting_sound L (c :: S) k H
      refine ⟨T, fun d hd => (hT d hd).elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) fun h => ?_, h⟩
      exact (List.mem_cons.1 h).imp_left fun h => by rw [h]; exact List.mem_cons_self

theorem covers_sound {p : Fin 3 → ℝ} : ∀ (n : Nat) (L : List Cb) (R : Rg), covers n L R = true → R.Has p → ∃ c ∈ L, c.Mem p
  | 0, _, _, H, _ => by simp [covers] at H
  | n + 1, L, R, H, h => by
    rw [covers] at H
    obtain ⟨T, hT, H⟩ := meeting_sound _ _ _ H
    have hT : ∀ c ∈ T, c ∈ L := fun c hc => (hT c hc).resolve_right List.not_mem_nil
    rw [Bool.or_eq_true] at H
    rcases H with H | H
    · obtain ⟨c, hc, H⟩ := List.any_eq_true.1 H
      exact ⟨c, hT c hc, Cb.has_sound H h⟩
    · split at H
      · cases H
      · rename_i q hq
        obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some hq
        rw [Bool.and_eq_true] at H
        obtain ⟨d, hd, h⟩ := (Cb.cut_sound hc h).elim (covers_sound n T _ H.1) (covers_sound n T _ H.2)
        exact ⟨d, hT d hd, h⟩

theorem bounds_sound (u : V4) : ∀ (C : List V4) (l h : Int) (k : Int → Int → Bool), bounds u C l h k = true → ∃ l' h', k l' h' = true
  | [], l, h, _, H => ⟨l, h, H⟩
  | _ :: C, _, _, k, H => by
    simp only [bounds, fI_eq] at H
    exact bounds_sound u C _ _ k H

theorem range_sound {C : List V4} {k : Rg → Bool} (H : range C k = true) : ∃ R, k R = true := by
  obtain ⟨_, _, H⟩ := bounds_sound _ _ _ _ _ H
  obtain ⟨_, _, H⟩ := bounds_sound _ _ _ _ _ H
  obtain ⟨_, _, H⟩ := bounds_sound _ _ _ _ _ H
  simp only [fI_eq] at H
  exact ⟨_, H⟩

/-! ## The tree -/

/-- The inequalities that hold if the solid is not locally Rupert. -/
structure Cond (x z m : ℝ) : Prop where
  gap : 1 / 2 ≤ x - z
  edge : polyEP.ev x z m - polyEN.ev x z m ≤ 0
  low : 0 < polyKP.ev x z m - polyKN.ev x z m
  slide : ∀ r : ℝ, (polyAP.ev x z m - polyAN.ev x z m) + (polyBP.ev x z m - polyBN.ev x z m) * r + (polyCP.ev x z m - polyCN.ev x z m) * r ^ 2 < 0 →
    (polyβP.ev x z m - polyβN.ev x z m) * r - (polyαP.ev x z m - polyαN.ev x z m) ≤ 0

theorem leaf_sound {L : List Cb} {t : Tree} {B : Bx} (H : leaf L t B = true) (hB : B.Fat) {x z m : ℝ} (h : B.Has x z m) (hc : Cond x z m) :
    0 < rowS.ev x z m ∧ ∃ c ∈ L, c.Mem (par x z m) := by
  cases t with
  | x | z | m => simp [leaf] at H
  | gap =>
    simp only [leaf, decide_eq_true_eq] at H
    have H := Nat.cast_lt (α := ℝ).2 H
    push_cast at H
    linarith [hc.gap, h.x₁, h.z₀]
  | edge =>
    have a : 0 < polyEP.ev x z m - polyEN.ev x z m := Poly.ok_sound H hB h
    linarith [hc.edge]
  | low =>
    have a : 0 ≤ polyKN.ev x z m - polyKP.ev x z m := Poly.ok_sound H hB h
    linarith [hc.low]
  | slide k =>
    simp only [leaf, Bool.and_eq_true] at H
    have a := Poly.ok_sound H.1 hB h
    have b := Poly.ok_sound H.2 hB h
    simp only [Sg, ite_true, Poly.lin_ev] at a b
    push_cast at a b
    have := hc.slide (k / 1024) (by linarith)
    linarith
  | cubes =>
    rw [leaf, corners_eq] at H
    obtain ⟨R, H⟩ := range_sound H
    have H : (rangeOK B.cs R && covers 30 L R) = true := H
    rw [Bool.and_eq_true] at H
    obtain ⟨s, hR⟩ := rangeOK_sound H.1 hB h
    exact ⟨s, covers_sound 30 L R H.2 hR⟩

theorem check_sound {L : List Cb} {x z m : ℝ} (hc : Cond x z m) : ∀ (t : Tree) (B : Bx), (∀ b, check L b t B = true) → B.Has x z m →
    0 < rowS.ev x z m ∧ ∃ c ∈ L, c.Mem (par x z m) := by
  have base : ∀ (t : Tree) (B : Bx), (decide (B.x₀ < B.x₁) && decide (B.z₀ < B.z₁) && decide (B.m₀ < B.m₁) &&
      (bif t.isCubes == t.isCubes then leaf L t B else true)) = true → B.Has x z m →
      0 < rowS.ev x z m ∧ ∃ c ∈ L, c.Mem (par x z m) := fun t B H h => by
    simp only [beq_self_eq_true, Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq] at H
    exact leaf_sound H.2 ⟨H.1.1.1, H.1.1.2, H.1.2⟩ h hc
  intro t
  induction t with
  | x l h il ih =>
    intro B H hB
    simp only [check, fN_eq, Bool.and_eq_true] at H
    obtain ⟨a, b, c, d, e, f⟩ := hB
    exact (le_total (65536 * x) _).elim (fun k => il _ (fun b => (H b).1) ⟨a, k, c, d, e, f⟩) fun k => ih _ (fun b => (H b).2) ⟨k, b, c, d, e, f⟩
  | z l h il ih =>
    intro B H hB
    simp only [check, fN_eq, Bool.and_eq_true] at H
    obtain ⟨a, b, c, d, e, f⟩ := hB
    exact (le_total (65536 * z) _).elim (fun k => il _ (fun b => (H b).1) ⟨a, b, c, k, e, f⟩) fun k => ih _ (fun b => (H b).2) ⟨a, b, k, d, e, f⟩
  | m l h il ih =>
    intro B H hB
    simp only [check, fN_eq, Bool.and_eq_true] at H
    obtain ⟨a, b, c, d, e, f⟩ := hB
    exact (le_total (65536 * m) _).elim (fun k => il _ (fun b => (H b).1) ⟨a, b, c, d, e, k⟩) fun k => ih _ (fun b => (H b).2) ⟨a, b, c, d, k, f⟩
  | gap => intro B H; have H := H false; simp only [check, fN_eq] at H; exact base .gap B H
  | edge => intro B H; have H := H false; simp only [check, fN_eq] at H; exact base .edge B H
  | low => intro B H; have H := H false; simp only [check, fN_eq] at H; exact base .low B H
  | slide k => intro B H; have H := H false; simp only [check, fN_eq] at H; exact base (.slide k) B H
  | cubes => intro B H; have H := H true; simp only [check, fN_eq] at H; exact base .cubes B H

end NearSept.Domain
