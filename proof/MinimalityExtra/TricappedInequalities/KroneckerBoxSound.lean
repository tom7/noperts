module

public import MinimalityExtra.TricappedInequalities.KroneckerBoxCheck

/-!
# Strict signs of polynomials in four variables on a dyadic box: the test is correct

`allPos_sound`: if the test succeeds, all polynomials of the list are positive in the box. `Tree4.sound`: the same for a division of the unit cube.
-/

@[expose] public section

namespace KroneckerBoxCheck

open KroneckerSign MvPolynomial

theorem Ix.sum {M : Type*} [AddCommMonoid M] (f : Ix → M) : ∑ i, f i = f .a + f .b + f .c + f .d := by
  rw [show (Finset.univ : Finset Ix) = {Ix.a, Ix.b, Ix.c, Ix.d} from rfl, Finset.sum_insert (by
      decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc, add_assoc]

/-- The grading: one degree for each pair `u i, v i`. -/
def wt (x : Ix × Bool) : Ix → ℕ := Pi.single x.1 1

/-- The exponents: `v i` is replaced by `1`. -/
def expo (w : Ix → ℕ) (x : Ix × Bool) : ℕ := bif x.2 then w x.1 else 0

/-! ## The homogeneous polynomial over the real numbers -/

/-- The product of the powers. -/
def padR (o : Ix → ℝ) (m n : Four ℕ) : ℝ :=
  o .a ^ (Poly4.sup m.a n.a - m.a) * o .b ^ (Poly4.sup m.b n.b - m.b) * (o .c ^ (Poly4.sup m.c n.c - m.c) * o .d ^ (Poly4.sup m.d n.d - m.d))

/-- The homogeneous polynomial. -/
def Poly4.evR (o x : Ix → ℝ) : Poly4 → ℝ
  | num n => n
  | var i => x i
  | add s t => padR o s.deg t.deg * s.evR o x + padR o t.deg s.deg * t.evR o x
  | sub s t => padR o s.deg t.deg * s.evR o x - padR o t.deg s.deg * t.evR o x
  | mul s t => s.evR o x * t.evR o x

theorem pad_cast (o : Four ℕ) (m n : Four ℕ) : ((Poly4.pad o m n : ℕ) : ℝ) = padR (fun i => (o.get i : ℝ)) m n := by
  simp [Poly4.pad, padR, Four.get]

theorem Poly4.ev_cast (o x : Four ℕ) (t : Poly4) : ((t.ev o x : ℤ) : ℝ) = t.evR (fun i => (o.get i : ℝ)) (fun i => (x.get i : ℝ)) := by
  induction t with
  | num n => simp [ev, evR]
  | var i => simp [ev, evR]
  | add s t hs ht =>
    rw [evR, ← hs, ← ht, ← pad_cast, ← pad_cast]
    change ((((Poly4.pad o s.deg t.deg : ℕ) : ℤ) * s.ev o x + ((Poly4.pad o t.deg s.deg : ℕ) : ℤ) * t.ev o x : ℤ) : ℝ) = _
    push_cast; rfl
  | sub s t hs ht =>
    rw [evR, ← hs, ← ht, ← pad_cast, ← pad_cast]
    change ((((Poly4.pad o s.deg t.deg : ℕ) : ℤ) * s.ev o x - ((Poly4.pad o t.deg s.deg : ℕ) : ℤ) * t.ev o x : ℤ) : ℝ) = _
    push_cast; rfl
  | mul s t hs ht =>
    rw [evR, ← hs, ← ht]
    change ((s.ev o x * t.ev o x : ℤ) : ℝ) = _
    push_cast; rfl

/-- The product of the powers with given exponents. -/
def full (o : Ix → ℝ) (m : Four ℕ) : ℝ := o .a ^ m.a * o .b ^ m.b * (o .c ^ m.c * o .d ^ m.d)

theorem full_sup (o : Ix → ℝ) (m n : Four ℕ) :
    padR o m n * full o m = full o ⟨Poly4.sup m.a n.a, Poly4.sup m.b n.b, Poly4.sup m.c n.c, Poly4.sup m.d n.d⟩ := by
  have e : ∀ (x : ℝ) (m n : ℕ), x ^ Poly4.sup m n = x ^ (Poly4.sup m n - m) * x ^ m := fun x m n => by
    rw [← pow_add, Nat.sub_add_cancel (by rw [Poly4.sup_eq]; exact le_max_left _ _)]
  simp only [full, padR]
  rw [e _ m.a, e _ m.b, e _ m.c, e _ m.d]; ring

theorem sup_comm (m n : ℕ) : Poly4.sup m n = Poly4.sup n m := by rw [Poly4.sup_eq, Poly4.sup_eq, max_comm]

theorem full_sup' (o : Ix → ℝ) (m n : Four ℕ) :
    padR o n m * full o n = full o ⟨Poly4.sup m.a n.a, Poly4.sup m.b n.b, Poly4.sup m.c n.c, Poly4.sup m.d n.d⟩ := by
  rw [full_sup, sup_comm n.a, sup_comm n.b, sup_comm n.c, sup_comm n.d]

theorem Poly4.evR_eq {o x y : Ix → ℝ} (h : ∀ i, x i = o i * y i) (t : Poly4) : t.evR o x = full o t.deg * t.val y := by
  induction t with
  | num n => simp [evR, full, deg, val]
  | var i => cases i <;> simp [evR, full, deg, val, h]
  | add s t hs ht =>
    rw [evR, hs, ht, val, show (Poly4.add s t).deg = ⟨sup s.deg.a t.deg.a, sup s.deg.b t.deg.b, sup s.deg.c t.deg.c, sup s.deg.d t.deg.d⟩ from rfl]
    linear_combination s.val y * full_sup o s.deg t.deg + t.val y * full_sup' o s.deg t.deg
  | sub s t hs ht =>
    rw [evR, hs, ht, val, show (Poly4.sub s t).deg = ⟨sup s.deg.a t.deg.a, sup s.deg.b t.deg.b, sup s.deg.c t.deg.c, sup s.deg.d t.deg.d⟩ from rfl]
    linear_combination s.val y * full_sup o s.deg t.deg - t.val y * full_sup' o s.deg t.deg
  | mul s t hs ht =>
    rw [evR, hs, ht, val, show (Poly4.mul s t).deg = ⟨s.deg.a + t.deg.a, s.deg.b + t.deg.b, s.deg.c + t.deg.c, s.deg.d + t.deg.d⟩ from rfl]
    simp only [full, pow_add]; ring

/-! ## The representation by an integer -/

section Rep

variable {kk : Ix × Bool → ℕ} {B : ℕ} {ρ : Ix × Bool → ℝ}

theorem rep_congr {m m' : Ix → ℕ} {a a' : ℝ} {z z' : ℤ} {n n' : ℕ} (h : Rep wt kk B ρ m a z n) (e1 : ∀ i,
    m' i = m i) (e2 : a' = a) (e3 : z' = z) (e4 : n' = n) :
    Rep wt kk B ρ m' a' z' n' := by
  rw [funext e1, e2, e3, e4]; exact h

theorem rep_num (n : ℕ) : Rep wt kk B ρ 0 (n : ℝ) (n : ℤ) n :=
  ⟨C (n : ℤ), C (n : ℤ), isWeightedHomogeneous_C wt _, fun e => by classical rw [coeff_C]; split_ifs <;> simp, by simp, by simp, by simp⟩

theorem rep_pow {m : Ix → ℕ} {x : ℝ} {z n : ℕ} (h : Rep wt kk B ρ m x (z : ℤ) n) (k : ℕ) : Rep wt kk B ρ (k • m) (x ^ k) ((z ^ k : ℕ) : ℤ) (n ^ k) :=
    by
  induction k with
  | zero => simpa using rep_num (kk := kk) (B := B) (ρ := ρ) 1
  | succ k ih =>
    have := ih.mul h
    rw [succ_nsmul, pow_succ, pow_succ, pow_succ, Nat.cast_mul]; exact this

variable {oR xR : Ix → ℝ} {o x ob xb : Four ℕ}

theorem rep_pad (ho : ∀ i, Rep wt kk B ρ (Pi.single i 1) (oR i) (o.get i : ℤ) (ob.get i)) (m n : Four ℕ) :
    Rep wt kk B ρ (fun i => Poly4.sup (m.get i) (n.get i) - m.get i) (padR oR m n) ((Poly4.pad o m n : ℕ) : ℤ) (Poly4.pad ob m n) := by
  have := ((rep_pow (ho .a) (Poly4.sup m.a n.a - m.a)).mul (rep_pow (ho .b) (Poly4.sup m.b n.b - m.b))).mul
    ((rep_pow (ho .c) (Poly4.sup m.c n.c - m.c)).mul (rep_pow (ho .d) (Poly4.sup m.d n.d - m.d)))
  rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul] at this
  refine rep_congr this (fun i => ?_) rfl rfl rfl
  cases i <;> simp [Four.get]

theorem rep_ev (ho : ∀ i, Rep wt kk B ρ (Pi.single i 1) (oR i) (o.get i : ℤ) (ob.get i)) (hx : ∀ i,
    Rep wt kk B ρ (Pi.single i 1) (xR i) (x.get i : ℤ) (xb.get i))
    (t : Poly4) : Rep wt kk B ρ t.deg.get (t.evR oR xR) (t.ev o x) (t.bound ob xb) := by
  have e1 : ∀ m n : Four ℕ, (fun i => Poly4.sup (m.get i) (n.get i) - m.get i) + m.get =
      Four.get ⟨Poly4.sup m.a n.a, Poly4.sup m.b n.b, Poly4.sup m.c n.c, Poly4.sup m.d n.d⟩ := fun m n => by
    funext i
    have : ∀ a b : ℕ, Poly4.sup a b - a + a = Poly4.sup a b := fun a b => Nat.sub_add_cancel (by rw [Poly4.sup_eq]; exact le_max_left _ _)
    cases i <;> exact this _ _
  have e2 : ∀ m n : Four ℕ, (fun i => Poly4.sup (n.get i) (m.get i) - n.get i) + n.get =
      Four.get ⟨Poly4.sup m.a n.a, Poly4.sup m.b n.b, Poly4.sup m.c n.c, Poly4.sup m.d n.d⟩ := fun m n => by
    rw [e1, sup_comm n.a, sup_comm n.b, sup_comm n.c, sup_comm n.d]
  induction t with
  | num n =>
    exact rep_congr (rep_num n) (fun i => by cases i <;> rfl) rfl rfl rfl
  | var i =>
    exact rep_congr (hx i) (fun j => by cases i <;> cases j <;> rfl) rfl rfl rfl
  | add s t hs ht =>
    have a := (rep_pad ho s.deg t.deg).mul hs
    have b := (rep_pad ho t.deg s.deg).mul ht
    rw [e1] at a; rw [e2] at b
    exact a.add b
  | sub s t hs ht =>
    have a := (rep_pad ho s.deg t.deg).mul hs
    have b := (rep_pad ho t.deg s.deg).mul ht
    rw [e1] at a; rw [e2] at b
    exact a.sub b
  | mul s t hs ht =>
    exact rep_congr (hs.mul ht) (fun i => by cases i <;> rfl) rfl rfl rfl

end Rep

/-! ## Different monomials have different places -/

/-- The places of the variables. -/
def place (n : Four ℕ) : Ix → ℕ
  | .a => 1
  | .b => n.a + 1
  | .c => (n.a + 1) * (n.b + 1)
  | .d => (n.a + 1) * (n.b + 1) * (n.c + 1)

theorem radix {A x y x' y' : ℕ} (h : x < A) (h' : x' < A) (e : x + A * y = x' + A * y') : x = x' ∧ y = y' := by
  have a := congrArg (· % A) e
  have b := congrArg (· / A) e
  have A0 : 0 < A := by omega
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at a
  simp only [Nat.add_mul_div_left _ _ A0, Nat.div_eq_of_lt h, Nat.div_eq_of_lt h', zero_add] at b
  exact ⟨a, b⟩

theorem weight_apply (d : Ix × Bool →₀ ℕ) (i : Ix) : Finsupp.weight wt d i = d (i, true) + d (i, false) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, wt, smul_eq_mul, Ix.sum]
  cases i <;> simp

theorem separates {n m : Four ℕ} (h : ∀ i, m.get i ≤ n.get i) : Separates wt (expo (place n)) m.get := by
  intro d d' hd hd' e
  have k : ∀ i, d (i, true) + d (i, false) = m.get i := fun i => by rw [← weight_apply, hd]
  have k' : ∀ i, d' (i, true) + d' (i, false) = m.get i := fun i => by rw [← weight_apply, hd']
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Ix.sum, expo, place, Bool.cond_true, Bool.cond_false, mul_zero, add_zero, mul_one] at e
  have l : ∀ i, d (i, true) < n.get i + 1 := fun i => by have := k i; have := h i; omega
  have l' : ∀ i, d' (i, true) < n.get i + 1 := fun i => by have := k' i; have := h i; omega
  obtain ⟨a, e⟩ := radix (A := n.a + 1) (y := d (.b, true) + (n.b + 1) * (d (.c, true) + (n.c + 1) * d (.d, true)))
    (y' := d' (.b, true) + (n.b + 1) * (d' (.c, true) + (n.c + 1) * d' (.d, true))) (l .a) (l' .a) (by linarith)
  obtain ⟨b, e⟩ := radix (l .b) (l' .b) e
  obtain ⟨c, e⟩ := radix (l .c) (l' .c) e
  have u : ∀ i, d (i, true) = d' (i, true) := fun i => by cases i; exacts [a, b, c, e]
  ext ⟨i, x⟩
  cases x
  · have := k i; have := k' i; have := u i; omega
  · exact u i

/-! ## The test is correct -/

/-- If the digits are small and the value is positive at one point, then it is positive at every point where no more variables vanish. -/
theorem pos_of_rep {wt' : Ix × Bool → Ix → ℕ} {kk : Ix × Bool → ℕ} {b N n n' : ℕ} {ρ ρ' : Ix × Bool → ℝ} {m : Ix →
    ℕ} {x x' : ℝ} (hb : 0 < b) (hs : Separates wt' kk m)
    (h : Rep wt' kk (2 ^ b) ρ m x (N : ℤ) n) (h' : Rep wt' kk (2 ^ b) ρ' m x' (N : ℤ) n') (hn : n < 2 ^ (b - 1)) (hn' : n' < 2 ^ (b - 1)) (hN :
        SmallDigits b N)
    (h0 : ∀ i, 0 ≤ ρ i) (h0' : ∀ i, 0 ≤ ρ' i) (hpos : ∀ i, 0 < ρ' i → 0 < ρ i) (hx' : 0 < x') : 0 < x := by
  classical
  obtain ⟨S, e, hw, hS⟩ := h.digits hb hs hn hN
  obtain ⟨S', e', hw', -⟩ := h'.digits hb hs hn' hN
  rw [e'] at hx'
  obtain ⟨d, hd, hd'⟩ := Finset.exists_lt_of_sum_lt (s := S') (f := fun _ => (0 : ℝ)) (by simpa using hx')
  have p' : 0 ≤ ∏ i, ρ' i ^ d i := Finset.prod_nonneg fun i _ => pow_nonneg (h0' i) _
  have c0 : N / 2 ^ (b * ∑ i, d i * kk i) % 2 ^ b ≠ 0 := fun h => by rw [h] at hd'; simp at hd'
  have q' : ∀ i, 0 < ρ' i ^ d i := fun i => by
    refine lt_of_le_of_ne (pow_nonneg (h0' i) _) fun h => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h.symm] at hd'; simp at hd'
  have q : 0 < ∏ i, ρ i ^ d i := Finset.prod_pos fun i _ => by
    rcases Nat.eq_zero_or_pos (d i) with h | h
    · rw [h]; simp
    · refine pow_pos (hpos i (lt_of_le_of_ne (h0' i) fun h1 => ?_)) _
      have := q' i
      rw [← h1, zero_pow h.ne'] at this; exact lt_irrefl _ this
  obtain ⟨d1, k1, k2⟩ := hS _ c0
  have := hs d1 d (hw d1 k1) (hw' d hd) k2
  subst this
  rw [e]
  refine Finset.sum_pos' (fun d _ => mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (h0 i) _)) ⟨d1, k1, mul_pos ?_ q⟩
  exact_mod_cast Nat.pos_of_ne_zero c0

/-- The point is in the box. The upper walls do not belong to the box. -/
def Box.Mem (B : Box) (x : Ix → ℝ) : Prop := ∀ i, 0 < B.p.get i ∧ (B.m.get i : ℝ) ≤ B.p.get i * x i ∧ B.p.get i * x i < B.m.get i + 1

theorem isZero_eq (m : ℕ) : isZero m = if m = 0 then 1 else 0 := by cases m <;> rfl

/-- The numbers `u i`, `v i`. -/
def point (u v : Ix → ℝ) (x : Ix × Bool) : ℝ := bif x.2 then u x.1 else v x.1

theorem rep_box (B : Box) (n : Four ℕ) (b : ℕ) (u v : Ix → ℝ) (t : Poly4) :
    Rep wt (expo (place n)) (2 ^ b) (point u v) t.deg.get (t.evR (fun i => B.p.get i * (v i + u i)) (fun i =>
        B.m.get i * v i + (B.m.get i + 1) * u i))
      (t.ev (B.one (powers n b)) (B.pt (powers n b))) (t.bound (B.one ⟨1, 1, 1, 1⟩) (B.pt ⟨1, 1, 1, 1⟩)) := by
  have hu : ∀ i, Rep wt (expo (place n)) (2 ^ b) (point u v) (Pi.single i 1) (u i) (((powers n b).get i : ℕ) : ℤ) 1 := fun i => by
    have := Rep.var (wt := wt) (kk := expo (place n)) (B := 2 ^ b) (ρ := point u v) (i, true)
    refine rep_congr this (fun _ => rfl) rfl ?_ rfl
    cases i <;> simp [expo, place, powers, Four.get, pow_mul]
  have hv : ∀ i, Rep wt (expo (place n)) (2 ^ b) (point u v) (Pi.single i 1) (v i) ((1 : ℕ) : ℤ) 1 := fun i => by
    have := Rep.var (wt := wt) (kk := expo (place n)) (B := 2 ^ b) (ρ := point u v) (i, false)
    exact rep_congr this (fun _ => rfl) rfl (by simp [expo]) rfl
  refine rep_ev (fun i => ?_) (fun i => ?_) t
  · have := ((hv i).add (hu i)).smul (B.p.get i)
    refine rep_congr this (fun _ => rfl) ?_ ?_ ?_
    · simp
    · cases i <;> simp [Box.one, Four.get]
    · cases i <;> simp [Box.one, Four.get]
  · have := ((hv i).smul (B.m.get i)).add ((hu i).smul ((B.m.get i + 1 : ℕ) : ℤ))
    refine rep_congr this (fun _ => rfl) ?_ ?_ ?_
    · simp
    · cases i <;> simp [Box.pt, Four.get]
    · cases i <;> simp only [Box.pt, Four.get, Int.natAbs_natCast, mul_one]

theorem onePos_sound {n : Four ℕ} {B : Box} {b : ℕ} (hb : 0 < b) {t : Poly4} (h : onePos n B b t = true) {x : Ix → ℝ} (hx : B.Mem x) (h0 : ∀ i,
    0 < x i) : 0 < t.val x := by
  simp only [onePos, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h2 : t.bound (B.one ⟨1, 1, 1, 1⟩) (B.pt ⟨1, 1, 1, 1⟩) < 2 ^ (b - 1) := Nat.le_of_ble_eq_true h2
  simp only [degOK, Bool.and_eq_true] at h1
  have hs := separates (n := n) (m := t.deg) fun i => by
    cases i
    exacts [Nat.le_of_ble_eq_true h1.1.1.1, Nat.le_of_ble_eq_true h1.1.1.2, Nat.le_of_ble_eq_true h1.1.2, Nat.le_of_ble_eq_true h1.2]
  have r := rep_box B n b (fun i => B.p.get i * x i - B.m.get i) (fun i => B.m.get i + 1 - B.p.get i * x i) t
  have r' := rep_box B n b (fun i => (B.probe.get i : ℝ)) (fun _ => 1) t
  have e' : t.evR (fun i => B.p.get i * ((fun _ => (1 : ℝ)) i + (fun i => (B.probe.get i : ℝ)) i)) (fun i => B.m.get i * (fun _ =>
      (1 : ℝ)) i + (B.m.get i + 1) * (fun i => (B.probe.get i : ℝ)) i) =
      ((t.ev (B.one B.probe) (B.pt B.probe) : ℤ) : ℝ) := by
    rw [Poly4.ev_cast]
    congr 1 <;> funext i <;> cases i <;> simp [Box.one, Box.pt, Four.get]
  rw [e'] at r'
  have p' : (0 : ℝ) < ((t.ev (B.one B.probe) (B.pt B.probe) : ℤ) : ℝ) := by
    revert h3
    cases t.ev (B.one B.probe) (B.pt B.probe) with
    | ofNat k => intro h3; have : 0 < k := Nat.le_of_ble_eq_true h3; simpa using this
    | negSucc k => intro h3; exact absurd h3 (by simp [isPos])
  rw [Poly4.evR_eq (y := x) (fun i => by ring)] at r
  have P : 0 < full (fun i => (B.p.get i : ℝ) * (B.m.get i + 1 - B.p.get i * x i + (B.p.get i * x i - B.m.get i))) t.deg := by
    have : ∀ i, (0 : ℝ) < (B.p.get i : ℝ) * (B.m.get i + 1 - B.p.get i * x i + (B.p.get i * x i - B.m.get i)) := fun i => by
      have : (0 : ℝ) < B.p.get i := Nat.cast_pos.2 (hx i).1
      ring_nf; exact this
    exact mul_pos (mul_pos (pow_pos (this _) _) (pow_pos (this _) _)) (mul_pos (pow_pos (this _) _) (pow_pos (this _) _))
  revert h4 r r'
  cases t.ev (B.one (powers n b)) (B.pt (powers n b)) with
  | negSucc k => intro h4; exact absurd h4 (by simp [small])
  | ofNat N =>
    intro h4 r r'
    simp only [small, Bool.and_eq_true] at h4
    have hN := smallDigits_of_mask hb (Nat.le_of_ble_eq_true h4.1) (Nat.eq_of_beq_eq_true h4.2)
    refine pos_of_mul_pos_right (pos_of_rep hb hs r r' h2 h2 hN ?_ ?_ ?_ p') P.le
    · rintro ⟨i, _ | _⟩
      · have := (hx i).2.2; simp only [point, Bool.cond_false]; linarith
      · have := (hx i).2.1; simp only [point, Bool.cond_true]; linarith
    · rintro ⟨i, _ | _⟩ <;> simp [point]
    · rintro ⟨i, _ | _⟩ h
      · have := (hx i).2.2; simp only [point, Bool.cond_false]; linarith
      · simp only [point, Bool.cond_true] at h ⊢
        have z : B.m.get i = 0 := by
          by_contra hh
          cases i <;> simp only [Box.probe, Four.get, isZero_eq] at h hh <;> simp [hh] at h
        rw [z]
        have := mul_pos (Nat.cast_pos (α := ℝ).2 (hx i).1) (h0 i)
        simpa using this

theorem allPosAux_sound {n : Four ℕ} {B : Box} {b : ℕ} (hb : 0 < b) {x : Ix → ℝ} (hx : B.Mem x) (h0 : ∀ i, 0 < x i) :
    ∀ l : List Poly4, allPosAux n B b l = true → ∀ t ∈ l, 0 < t.val x
  | [], _ => by simp
  | t :: l, h => by
    simp only [allPosAux, Bool.and_eq_true] at h
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    exacts [onePos_sound hb h.1 hx h0, allPosAux_sound hb hx h0 l h.2 s hs]

/-- **The test for a box.** -/
theorem allPos_sound {n : Four ℕ} {B : Box} {l : List Poly4} (h : allPos n B l = true) {x : Ix → ℝ} (hx : B.Mem x) (h0 : ∀ i, 0 < x i) : ∀ t ∈ l,
    0 < t.val x :=
  allPosAux_sound (by omega) hx h0 l h

theorem Box.Mem.split {B : Box} {x : Ix → ℝ} (h : B.Mem x) (i : Ix) : (B.lo i).Mem x ∨ (B.hi i).Mem x := by
  have key : ∀ {m p : ℕ} {y : ℝ}, 0 < p ∧ (m : ℝ) ≤ p * y ∧ p * y < m + 1 →
      (0 < 2 * p ∧ ((2 * m : ℕ) : ℝ) ≤ (2 * p : ℕ) * y ∧ (2 * p : ℕ) * y < (2 * m : ℕ) + 1) ∨
      (0 < 2 * p ∧ ((2 * m + 1 : ℕ) : ℝ) ≤ (2 * p : ℕ) * y ∧ (2 * p : ℕ) * y < (2 * m + 1 : ℕ) + 1) := fun {m p y} ⟨h1, h2, h3⟩ => by
    push_cast
    rcases lt_or_ge (2 * (p * y)) (2 * m + 1 : ℝ) with k | k
    · left; exact ⟨by omega, by linarith, by linarith⟩
    · right; exact ⟨by omega, by linarith, by linarith⟩
  refine (key (h i)).imp (fun k j => ?_) fun k j => ?_
  · cases i <;> cases j <;> first | exact k | exact h .a | exact h .b | exact h .c | exact h .d
  · cases i <;> cases j <;> first | exact k | exact h .a | exact h .b | exact h .c | exact h .d

theorem Tree4.sound_box {gs : List Goal} {x : Ix → ℝ} (h0 : ∀ i, 0 < x i) : ∀ (T : Tree4) (i : Ix) (B : Box), T.check gs i B = true → B.Mem x → ∃ k,
    ∀ t ∈ (pick gs k).l, 0 < t.val x
  | L k, _, _, h, hx => ⟨k, allPos_sound h hx h0⟩
  | N s t, i, B, h, hx => by
    simp only [Tree4.check, Bool.and_eq_true] at h
    exact (hx.split i).elim (Tree4.sound_box h0 s _ _ h.1) (Tree4.sound_box h0 t _ _ h.2)

theorem Box.mem_unit {x : Ix → ℝ} (h0 : ∀ i, 0 < x i) (h1 : ∀ i, x i < 1) : Box.unit.Mem x := fun i => by
  cases i <;> simp [Box.unit, Four.get, h1, (h0 _).le]

/-- **The test for the unit cube.** At every point of the open cube all polynomials of one of the lists are positive. -/
theorem Tree4.sound {gs : List Goal} {T : Tree4} (h : T.check gs .a Box.unit = true) {x : Ix → ℝ} (h0 : ∀ i, 0 < x i) (h1 : ∀ i, x i < 1) :
    ∃ k, ∀ t ∈ (pick gs k).l, 0 < t.val x := Tree4.sound_box h0 T _ _ h (Box.mem_unit h0 h1)

end KroneckerBoxCheck
