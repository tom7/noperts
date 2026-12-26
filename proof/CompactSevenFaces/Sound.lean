module

public import Compact.LocalLeaf
public import CompactSevenFaces.Check

@[expose] public section

/-!
# Solids with seven faces and a symmetry of order three: the checker is correct

`Expr.rep`: the large integer `ev` of an expression stands for its value (`Compact.Local.Rep`). `Ok.sound`: if the test succeeds, then for all parameters in the
box the solid is small, or there are a view and a motion for which all the inequalities of the chart are true.
-/

namespace CompactSevenFaces

open Compact.Local MinimalityExtra.ThreefoldBoxes

/-! ### Arithmetic -/

theorem natSub_eq (m n : ℕ) : natSub m n = (m : ℤ) - n := by
  unfold natSub
  cases h : Nat.sub n m with
  | zero => have : n - m = 0 := h; show ((m - n : ℕ) : ℤ) = _; omega
  | succ k => have : n - m = k + 1 := h; show Int.negSucc k = _; omega

theorem natNeg_eq (m : ℕ) : natNeg m = -(m : ℤ) := by cases m <;> rfl

theorem add_eq (a b : ℤ) : add a b = a + b := by
  cases a <;> cases b
  · rfl
  · exact (natSub_eq _ _).trans (by simp only [Int.ofNat_eq_natCast]; omega)
  · exact (natSub_eq _ _).trans (by simp only [Int.ofNat_eq_natCast]; omega)
  · rfl

theorem sub_eq (a b : ℤ) : sub a b = a - b := by
  cases a <;> cases b
  · exact natSub_eq _ _
  · show ((_ + (_ + 1) : ℕ) : ℤ) = _; simp only [Int.ofNat_eq_natCast]; omega
  · show Int.negSucc (_ + _) = _; simp only [Int.ofNat_eq_natCast]; omega
  · exact (natSub_eq _ _).trans (by omega)

theorem mul_eq (a b : ℤ) : mul a b = a * b := by
  cases a <;> cases b
  · rfl
  · exact (natNeg_eq _).trans (by simp only [Nat.mul_eq, Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring)
  · exact (natNeg_eq _).trans (by simp only [Nat.mul_eq, Int.ofNat_eq_natCast, Int.negSucc_eq]; push_cast; ring)
  · show ((_ * _ : ℕ) : ℤ) = _; simp only [Int.negSucc_eq]; push_cast; ring

/-- A product of four numbers for the four parameters. -/
theorem rep_prod {N0 N1 N2 N3 : ℤ} {F0 F1 F2 F3 : ℝ} {k0 k1 k2 k3 : ℕ} {K : Ctx} (h0 : Rep K (Deg.u 0 k0) 1 N0 F0) (h1 : Rep K (Deg.u 1 k1) 1 N1 F1)
    (h2 : Rep K (Deg.u 2 k2) 1 N2 F2) (h3 : Rep K (Deg.u 3 k3) 1 N3 F3) :
    Rep K ⟨k0, k1, k2, k3, 0⟩ 1 (Int.mul (Int.mul N0 N1) (Int.mul N2 N3)) (F0 * F1 * (F2 * F3)) := by
  have h4 := (h0.mul h1).mul (h2.mul h3)
  have e : ((Deg.u 0 k0).add (Deg.u 1 k1)).add ((Deg.u 2 k2).add (Deg.u 3 k3)) = ⟨k0, k1, k2, k3, 0⟩ :=
    Deg.ext' fun i => by simp only [Deg.at_add]; fin_cases i <;> simp [Deg.u, V5.put, V5.at]
  rw [e] at h4; exact h4

/-! ### The value of an expression -/

namespace Expr

/-- The value at the parameters `x`, with the numbers `u` for the view and the motion. -/
def val (x : V5 ℝ) (u : ℕ → ℝ) : Expr → ℝ
  | num n => n
  | var i => x.at i
  | wit j => u j
  | add a b => a.val x u + b.val x u
  | sub a b => a.val x u - b.val x u
  | mul a b => a.val x u * b.val x u
  | up _ a => a.val x u

variable {x : V5 ℝ} {u : ℕ → ℝ}

theorem withNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : withNat n f = f n := by cases n <;> rfl

theorem val_lift (d : Deg) (a : Expr) : (lift d a).val x u = a.val x u := by
  unfold lift; split
  · rfl
  · simp only [withNat_eq]; rfl

@[simp] theorem val_add (a b : Expr) : (a + b).val x u = a.val x u + b.val x u := congrArg₂ (· + ·) (val_lift _ _) (val_lift _ _)
@[simp] theorem val_sub (a b : Expr) : (a - b).val x u = a.val x u - b.val x u := congrArg₂ (· - ·) (val_lift _ _) (val_lift _ _)
@[simp] theorem val_mul (a b : Expr) : (a * b).val x u = a.val x u * b.val x u := rfl
@[simp] theorem val_intCast (n : ℤ) : ((n : ℤ) : Expr).val x u = n := rfl
@[simp] theorem val_wit (j : ℕ) : (wit j).val x u = u j := rfl
@[simp] theorem val_var (i : ℕ) : (var i).val x u = x.at i := rfl
@[simp] theorem val_twice (a : Expr) : (twice a).val x u = twice (a.val x u) := val_add a a

theorem cts_at (i : ℕ) : Cts fun x => x.at i := fun x z => by unfold V5.at seg; split <;> fun_prop

theorem cts_val {u : V5 ℝ → ℕ → ℝ} (hu : ∀ j, Cts fun x => u x j) : ∀ e : Expr, Cts fun x => e.val x (u x)
  | num _ => fun _ _ => continuous_const
  | var i => cts_at i
  | wit j => hu j
  | add a b => fun x z => (cts_val hu a x z).add (cts_val hu b x z)
  | sub a b => fun x z => (cts_val hu a x z).sub (cts_val hu b x z)
  | mul a b => fun x z => (cts_val hu a x z).mul (cts_val hu b x z)
  | up _ a => cts_val hu a

/-! ### The large integer -/

variable {K : Ctx} {C : ℕ} {U : ℕ → ℤ}

theorem eqDeg_iff {d e : Deg} (h : eqDeg d e = true) : d = e := by
  unfold eqDeg at h
  rw [Bool.and_eq_true] at h
  exact Deg.ext' fun i => le_antisymm (Deg.le_iff h.1 i) (Deg.le_iff h.2 i)

theorem bound_max (hC : 1 ≤ C) (a b m n : ℕ) : a * C ^ m + b * C ^ n ≤ (a + b) * C ^ max m n := by
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hC (le_max_left _ _))) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hC (le_max_right _ _)))

/-- The large integer of an expression, if the numbers for the view and the motion are at most `C`. -/
theorem rep (hC : 1 ≤ C) (hU : ∀ j, Rep K one C (U j) (u j)) (hx : K.x = x) :
    ∀ e : Expr, e.ok = true → Rep K e.deg (e.bound * C ^ e.wdeg) (e.ev K.P K.Q U) (e.val x u)
  | num n, _ => by
    have h1 := (Rep.one (K := K)).smul n
    have e : Int.mul n 1 = n := Int.mul_one n
    rw [e] at h1
    show Rep K ⟨0, 0, 0, 0, 0⟩ (n.natAbs * C ^ 0) n (n : ℝ)
    simpa using h1
  | var i, h => by
    have hi : i < 4 := by simpa [ok] using h
    have h1 := Rep.pt (K := K) ⟨i, by omega⟩
    have e : (pts K.lo K.hi K.Y).at i = K.lo.at i + K.hi.at i * K.Y.at i := by interval_cases i <;> rfl
    rw [hx] at h1
    show Rep K (Deg.u i 1) (1 * C ^ 0) ((pts K.lo K.hi K.Y).at i) (x.at i)
    rw [e]; simpa using h1
  | wit j, _ => by
    show Rep K one (1 * C ^ 1) (U j) (u j)
    simpa using hU j
  | add a b, h => by
    simp only [ok, Bool.and_eq_true] at h
    have h1 := (rep hC hU hx a h.2.1).add (eqDeg_iff h.1 ▸ rep hC hU hx b h.2.2)
    show Rep K a.deg _ (CompactSevenFaces.add (a.ev K.P K.Q U) (b.ev K.P K.Q U)) _
    rw [add_eq]; exact h1.mono (bound_max hC _ _ _ _)
  | sub a b, h => by
    simp only [ok, Bool.and_eq_true] at h
    have h1 := (rep hC hU hx a h.2.1).sub (eqDeg_iff h.1 ▸ rep hC hU hx b h.2.2)
    show Rep K a.deg _ (CompactSevenFaces.sub (a.ev K.P K.Q U) (b.ev K.P K.Q U)) _
    rw [sub_eq]; exact h1.mono (bound_max hC _ _ _ _)
  | mul a b, h => by
    simp only [ok, Bool.and_eq_true] at h
    have h1 := (rep hC hU hx a h.1).mul (rep hC hU hx b h.2)
    show Rep K (a.deg.add b.deg) (a.bound * b.bound * C ^ (a.wdeg + b.wdeg)) (CompactSevenFaces.mul (a.ev K.P K.Q U) (b.ev K.P K.Q U)) _
    rw [mul_eq]; exact h1.mono (by rw [pow_add]; exact le_of_eq (by ring))
  | up d a, h => by
    simp only [ok, Bool.and_eq_true, Nat.beq_eq] at h
    have w := fun i : Fin 5 => fun j => (Rep.wt1 (K := K) i).pow j
    have h1 := (rep_prod (w 0 d.x0) (w 1 d.x1) (w 2 d.x2) (w 3 d.x3)).mul (rep hC hU hx a h.2)
    rw [show (⟨d.x0, d.x1, d.x2, d.x3, 0⟩ : Deg) = d by rw [← h.1]] at h1
    show Rep K (d.add a.deg) (a.bound * C ^ a.wdeg) (CompactSevenFaces.mul (powers (wts K.den K.Y) d) (a.ev K.P K.Q U)) (a.val x u)
    rw [mul_eq, powers]
    simp only [one_pow, one_mul, mul_one] at h1
    simp only [pw_eq]; exact h1

end Expr

/-! ### The box and the numbers of a leaf -/

theorem isBox_iff {k c : V5 ℕ} (h : isBox k c = true) :
    (c.x0 < 2 ^ k.x0 ∧ c.x1 < 2 ^ k.x1 ∧ c.x2 < 2 ^ k.x2 ∧ c.x3 < 2 ^ k.x3) ∧ k.x4 = 0 ∧ c.x4 = 0 := by
  unfold isBox at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨⟨h0, h1, h2, h3⟩, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5⟩

/-- The parameters are in the box `[c, c + 1] / 2 ^ k`. -/
def InBox (k c : V5 ℕ) (x : V5 ℝ) : Prop := In (pows k) (low c) (high c) x

/-- The context for a point of the box that is not at an upper end. -/
noncomputable def boxCtx {k c : V5 ℕ} (h : isBox k c = true) (b : ℕ) (d : Deg) {x : V5 ℝ} (hx : In' (pows k) (low c) (high c) x) : Ctx where
  lo := low c
  hi := high c
  den := pows k
  B := pows k
  Y := ys b d
  y := ⟨yOf (pows k).x0 (low c).x0 (high c).x0 x.x0, yOf (pows k).x1 (low c).x1 (high c).x1 x.x1, yOf (pows k).x2 (low c).x2 (high c).x2 x.x2,
    yOf (pows k).x3 (low c).x3 (high c).x3 x.x3, yOf (pows k).x4 (low c).x4 (high c).x4 x.x4⟩
  x := x
  hx := fun i => by have := (yOf_spec (hx i).1 (hx i).2).1; fin_cases i <;> exact this
  hy := fun i => by have := (yOf_spec (hx i).1 (hx i).2).2; fin_cases i <;> exact this
  hl := fun i => by
    obtain ⟨⟨h0, h1, h2, h3⟩, -⟩ := isBox_iff h
    fin_cases i
    · exact h0.le
    · exact h1.le
    · exact h2.le
    · exact h3.le
    · exact Nat.zero_le 1
  hh := fun i => by
    obtain ⟨⟨h0, h1, h2, h3⟩, -⟩ := isBox_iff h
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact le_refl 1
  hd := fun i => by fin_cases i <;> first | exact Nat.two_pow_pos _ | exact Nat.one_pos
  hB := fun _ => le_rfl

/-- The coordinate from -1 to 1 in the box. -/
def tau (k c : V5 ℕ) (x : V5 ℝ) (i : Fin 5) : ℝ := 2 * ((pows k).at i * x.at i - (low c).at i) - 1

/-- The nine numbers of the leaf at the parameters `x`. -/
noncomputable def linR (m n D : ℕ) (k c : V5 ℕ) (x : V5 ℝ) (j : ℕ) : ℝ :=
  let s := 9 * m + 4 * n * j
  coef m (m * j) D + coef n s D * tau k c x 0 + (coef n (s + n) D * tau k c x 1 + coef n (s + 2 * n) D * tau k c x 2 + coef n (s + 3 * n) D * tau k c x 3)

theorem cts_linR (m n D : ℕ) (k c : V5 ℕ) (j : ℕ) : Cts fun x => linR m n D k c x j := fun x z => by
  have h : ∀ i, Continuous fun ε => tau k c (seg x z ε) i := fun i =>
    (continuous_const.mul ((continuous_const.mul (Expr.cts_at i x z)).sub continuous_const)).sub continuous_const
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  unfold linR; fun_prop

theorem coef_le (w n D : ℕ) : (coef w n D).natAbs ≤ 2 ^ (w - 1) := by
  have h1 : D / 2 ^ n % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : 2 ^ w ≤ 2 * 2 ^ (w - 1) := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
  show (((D / 2 ^ n % 2 ^ w : ℕ) : ℤ) - ((2 ^ (w - 1) : ℕ) : ℤ)).natAbs ≤ _
  omega

section Leaf
variable {k c : V5 ℕ} (h : isBox k c = true) {b : ℕ} {d : Deg} {x : V5 ℝ} (hx : In' (pows k) (low c) (high c) x)

theorem rep_tau (i : Fin 5) : Rep (boxCtx h b d hx) (Deg.u i 1) 1 (tnum ((pows k).at i) ((ys b d).at i)) (tau k c x i) := by
  set K := boxCtx h b d hx with hK
  refine ⟨MvPolynomial.C (-(K.den.at i : ℤ)) + MvPolynomial.C (K.den.at i : ℤ) * MvPolynomial.X i, ?_, ?_, fun j => degreeOf_lin _ _ _ _, ?_⟩
  · show _ = (((pows k).at i : ℕ) : ℤ) * ((ys b d).at i - 1)
    have e1 : K.den = pows k := rfl
    have e2 : K.Y = ys b d := rfl
    simp [e1, e2]; ring
  · have h1 := K.hx i
    have h2 : (K.hi.at i : ℝ) = K.lo.at i + 1 := by fin_cases i <;> simp [hK, boxCtx, high, low, V5.at]
    have h3 : tau k c x i = 2 * (K.den.at i * K.x.at i - K.lo.at i) - 1 := rfl
    rw [Ctx.W_u, pow_one, h3]
    rw [h2] at h1
    have h4 : ∀ a : ℤ, (MvPolynomial.aeval fun j : Fin 5 => K.y.at j) (MvPolynomial.C a : P5) = (a : ℝ) := fun a => by
      rw [MvPolynomial.aeval_C]; rfl
    rw [map_add, map_mul, h4, h4, MvPolynomial.aeval_X]
    push_cast
    linear_combination (-2 * (K.den.at i : ℝ)) * h1
  · refine (nrm_lin _ _ _).trans ?_
    rw [Ctx.m_u, pow_one, Int.natAbs_neg, Int.natAbs_natCast]; have := K.hB i; omega

theorem rep_lin {m n : ℕ} (hmn : n + 1 ≤ m) (D j : ℕ) :
    let w := wts (pows k) (ys b d); let y := ys b d
    Rep (boxCtx h b d hx) Expr.one (2 ^ (m + 2)) (lin m n D (Int.mul (Int.mul w.x0 w.x1) (Int.mul w.x2 w.x3))
      (Int.mul (Int.mul (tnum (pows k).x0 y.x0) w.x1) (Int.mul w.x2 w.x3)) (Int.mul (Int.mul w.x0 (tnum (pows k).x1 y.x1)) (Int.mul w.x2 w.x3))
      (Int.mul (Int.mul w.x0 w.x1) (Int.mul (tnum (pows k).x2 y.x2) w.x3)) (Int.mul (Int.mul w.x0 w.x1) (Int.mul w.x2 (tnum (pows k).x3 y.x3))) j)
      (linR m n D k c x j) := by
  intro w y
  set K := boxCtx h b d hx
  have w0 : Rep K (Deg.u 0 1) 1 w.x0 1 := Rep.wt1 0
  have w1 : Rep K (Deg.u 1 1) 1 w.x1 1 := Rep.wt1 1
  have w2 : Rep K (Deg.u 2 1) 1 w.x2 1 := Rep.wt1 2
  have w3 : Rep K (Deg.u 3 1) 1 w.x3 1 := Rep.wt1 3
  have t0 := rep_tau h (b := b) (d := d) hx 0
  have t1 := rep_tau h (b := b) (d := d) hx 1
  have t2 := rep_tau h (b := b) (d := d) hx 2
  have t3 := rep_tau h (b := b) (d := d) hx 3
  have a := rep_prod w0 w1 w2 w3
  have a0 := rep_prod t0 w1 w2 w3
  have a1 := rep_prod w0 t1 w2 w3
  have a2 := rep_prod w0 w1 t2 w3
  have a3 := rep_prod w0 w1 w2 t3
  have q := ((a.smul' (coef_le m (m * j) D)).add (a0.smul' (coef_le n (9 * m + 4 * n * j) D))).add
    (((a1.smul' (coef_le n (9 * m + 4 * n * j + n) D)).add (a2.smul' (coef_le n (9 * m + 4 * n * j + 2 * n) D))).add
      (a3.smul' (coef_le n (9 * m + 4 * n * j + 3 * n) D)))
  have hN : ∀ {N N' : ℤ} {C C' : ℕ} {F F' : ℝ}, Rep K Expr.one C N F → N = N' → C ≤ C' → F = F' → Rep K Expr.one C' N' F' := by
    rintro N _ C C' F _ h1 rfl h2 rfl; exact h1.mono h2
  refine hN q ?_ ?_ ?_
  · unfold lin; simp only [add_eq, mul_eq]; rfl
  · have h1 : 2 ^ (m - 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (n - 1) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
    have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
    omega
  · unfold linR; ring

theorem rep_ones (e : Deg) (he : e.x4 = 0) : ∃ ε : ℝ, 0 < ε ∧ (∀ x (hx : In' (pows k) (low c) (high c) x), Rep (boxCtx h b d hx) e 1 (ones (ys b d) e) ε) := by
  have hp : ∀ i : Fin 5, (0 : ℝ) < ((pows k).at i : ℝ) := fun i => by
    have : 0 < (pows k).at i := by fin_cases i <;> first | exact Nat.two_pow_pos _ | exact Nat.one_pos
    exact_mod_cast this
  refine ⟨((1 / ((pows k).at 0 : ℝ)) ^ e.x0 * (1 / ((pows k).at 1 : ℝ)) ^ e.x1) * ((1 / ((pows k).at 2 : ℝ)) ^ e.x2 * (1 / ((pows k).at 3 : ℝ)) ^ e.x3), ?_, fun x hx => ?_⟩
  · have q := fun i => one_div_pos.2 (hp i)
    exact mul_pos (mul_pos (pow_pos (q 0) _) (pow_pos (q 1) _)) (mul_pos (pow_pos (q 2) _) (pow_pos (q 3) _))
  set K := boxCtx h b d hx
  have o : ∀ i : Fin 5, Rep K (Deg.u i 1) 1 (1 + K.Y.at i) (1 / (K.den.at i : ℝ)) := fun i => by
    refine ⟨MvPolynomial.C 1 + MvPolynomial.C 1 * MvPolynomial.X i, by simp, ?_, fun j => degreeOf_lin _ _ _ _, ?_⟩
    · have : (K.den.at i : ℝ) ≠ 0 := (hp i).ne'
      rw [Ctx.W_u, pow_one]; simp; field_simp
    · refine (nrm_lin _ _ _).trans ?_
      rw [Ctx.m_u, pow_one]; have := K.hB i; have := K.hd i; simp; omega
  have h1 := rep_prod ((o 0).pow e.x0) ((o 1).pow e.x1) ((o 2).pow e.x2) ((o 3).pow e.x3)
  have e1 : (⟨e.x0, e.x1, e.x2, e.x3, 0⟩ : Deg) = e := by rw [← he]
  rw [e1] at h1
  unfold ones Expr.powers
  simp only [pw_eq]
  exact h1

end Leaf

theorem allE_iff {p : Expr → Bool} : ∀ {l : List Expr}, allE p l = true → ∀ e ∈ l, p e = true
  | [], _, _, h => absurd h List.not_mem_nil
  | e :: l, h, e', h' => by
    simp only [allE, Bool.and_eq_true] at h
    rcases List.mem_cons.mp h' with rfl | h'
    · exact h.1
    · exact allE_iff h.2 _ h'

/-- The digits are large enough. -/
theorem bits_spec {e : Expr} {d : Deg} {k : V5 ℕ} {m : ℕ} (hd : e.deg.le d = true) (h4 : d.x4 = 0) (hw : e.wdeg ≤ 2) (hb : e.bound < 2 ^ c0) :
    (e.bound * (2 ^ (m + 2)) ^ e.wdeg + 1) * mu (pows k) e.deg < 2 ^ (bits d m k - 1) := by
  have hl := Deg.le_iff hd
  have l0 := hl 0; have l1 := hl 1; have l2 := hl 2; have l3 := hl 3; have l4 := hl 4
  have e4 : e.deg.x4 = 0 := by have : e.deg.x4 ≤ d.x4 := l4; omega
  set S := ((k.x0 + 1) * d.x0 + (k.x1 + 1) * d.x1) + ((k.x2 + 1) * d.x2 + (k.x3 + 1) * d.x3) with hS
  have hm : mu (pows k) e.deg ≤ 2 ^ S := by
    have q : ∀ {a u v : ℕ}, u ≤ v → (2 * 2 ^ a) ^ u ≤ 2 ^ ((a + 1) * v) := by
      intro a u v h
      rw [← pow_succ', ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ h)
    have e : mu (pows k) e.deg = (2 * 2 ^ k.x0) ^ e.deg.x0 * (2 * 2 ^ k.x1) ^ e.deg.x1 * (2 * 2 ^ k.x2) ^ e.deg.x2 * (2 * 2 ^ k.x3) ^ e.deg.x3 *
        (2 * 1) ^ e.deg.x4 := rfl
    rw [e, e4, pow_zero, mul_one, hS, pow_add, pow_add, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (q l0) (q l1)) (q l2)) (q l3)
  have h1 : (2 ^ (m + 2)) ^ e.wdeg ≤ 2 ^ (2 * m + 4) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h2 : e.bound * (2 ^ (m + 2)) ^ e.wdeg + 1 ≤ 2 ^ c0 * 2 ^ (2 * m + 4) := by
    have := Nat.mul_le_mul (Nat.succ_le_of_lt hb) h1
    have := Nat.two_pow_pos (m + 2)
    have : 0 < (2 ^ (m + 2)) ^ e.wdeg := Nat.pow_pos this
    nlinarith
  calc _ ≤ (2 ^ c0 * 2 ^ (2 * m + 4)) * 2 ^ S := Nat.mul_le_mul h2 hm
    _ = 2 ^ (c0 + (2 * m + 4) + S) := by rw [← pow_add, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by omega) (by
      show _ < (c0 + (2 * m + 6)) + (((k.x0 + 1) * d.x0 + (k.x1 + 1) * d.x1) + ((k.x2 + 1) * d.x2 + (k.x3 + 1) * d.x3)) - 1; omega)

/-- **A leaf.** The inequalities are true on the closed box. -/
theorem leaf_sound {C : Chart} (hC : C.d.x4 = 0) {t m n D : ℕ} {k c : V5 ℕ} (hbox : isBox k c = true) (h : leafOk C t m n D k c = true)
    {e : Expr} (he : e ∈ C.ineqs t) {x : V5 ℝ} (hx : InBox k c x) : 0 < e.val x (linR m n D k c x) := by
  unfold leafOk at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have g := allE_iff h1 e he
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at g
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := g
  have q := allE_iff h3 e he
  obtain ⟨ε, h0, hε⟩ := rep_ones hbox (b := bits C.d m k) (d := C.d) C.d hC
  have key : 0 ≤ e.val x (linR m n D k c x) - ε := by
    refine closed_of_half (F := fun x => e.val x (linR m n D k c x) - ε) (fun x z => (Expr.cts_val (cts_linR m n D k c) e x z).sub continuous_const)
      (den := pows k) (fun i => by fin_cases i <;> first | exact Nat.two_pow_pos _ | exact Nat.one_pos) (fun x hx => ?_) hx
    have r := Expr.rep (K := boxCtx hbox (bits C.d m k) C.d hx) (Nat.one_le_two_pow (n := m + 2)) (fun j => rep_lin hbox hx h2 D j) rfl e g1
    rw [Expr.eqDeg_iff g2] at r
    replace r := r.sub (hε x hx)
    rw [sub_eq] at q
    refine Rep.nonneg (d' := C.d) (b := bits C.d m k) ?_ (Deg.le_refl _) rfl r ?_ q
    · show 0 < c0 + _ + _; unfold c0; omega
    · rw [Ctx.m_eq]; exact Expr.eqDeg_iff g2 ▸ bits_spec (d := e.deg) (Deg.le_refl _) (by rw [Expr.eqDeg_iff g2]; exact hC) g3 g4
  linarith

/-! ### The tree -/

theorem InBox.split {k c : V5 ℕ} {x : V5 ℝ} (hx : InBox k c x) {i : ℕ} (hi : i < 4) :
    InBox (k.put i (k.at i + 1)) (c.put i (2 * c.at i)) x ∨ InBox (k.put i (k.at i + 1)) (c.put i (2 * c.at i + 1)) x := by
  have key : ∀ {k c : ℕ} {x : ℝ}, ((c : ℕ) : ℤ) ≤ ((2 ^ k : ℕ) : ℝ) * x ∧ ((2 ^ k : ℕ) : ℝ) * x ≤ ((c + 1 : ℕ) : ℤ) →
      (((2 * c : ℕ) : ℤ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) * x ∧ ((2 ^ (k + 1) : ℕ) : ℝ) * x ≤ ((2 * c + 1 : ℕ) : ℤ)) ∨
      (((2 * c + 1 : ℕ) : ℤ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) * x ∧ ((2 ^ (k + 1) : ℕ) : ℝ) * x ≤ ((2 * c + 1 + 1 : ℕ) : ℤ)) := by
    intro k c x h
    push_cast at h ⊢
    rw [pow_succ]
    rcases le_total ((2 : ℝ) ^ k * 2 * x) (2 * c + 1) with h1 | h1
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4
  interval_cases i
  · exact (key h0).imp (fun h j => by fin_cases j <;> assumption) (fun h j => by fin_cases j <;> assumption)
  · exact (key h1).imp (fun h j => by fin_cases j <;> assumption) (fun h j => by fin_cases j <;> assumption)
  · exact (key h2).imp (fun h j => by fin_cases j <;> assumption) (fun h j => by fin_cases j <;> assumption)
  · exact (key h3).imp (fun h j => by fin_cases j <;> assumption) (fun h j => by fin_cases j <;> assumption)

theorem isBox_split {k c : V5 ℕ} (h : isBox k c = true) {i : ℕ} (hi : i < 4) :
    isBox (k.put i (k.at i + 1)) (c.put i (2 * c.at i)) = true ∧ isBox (k.put i (k.at i + 1)) (c.put i (2 * c.at i + 1)) = true := by
  obtain ⟨⟨h0, h1, h2, h3⟩, h4, h5⟩ := isBox_iff h
  have q : ∀ {c k : ℕ}, c < 2 ^ k → 2 * c < 2 ^ (k + 1) ∧ 2 * c + 1 < 2 ^ (k + 1) := fun h => by rw [pow_succ]; omega
  have hb : ∀ k c : V5 ℕ, (c.x0 < 2 ^ k.x0 ∧ c.x1 < 2 ^ k.x1 ∧ c.x2 < 2 ^ k.x2 ∧ c.x3 < 2 ^ k.x3) → k.x4 = 0 → c.x4 = 0 → isBox k c = true := by
    rintro k c ⟨h0, h1, h2, h3⟩ h4 h5
    unfold isBox
    simp only [Bool.and_eq_true, Nat.blt_eq]
    exact ⟨h0, h1, h2, h3, by rw [h4]; rfl, by rw [h5]; rfl⟩
  interval_cases i
  · exact ⟨hb _ _ ⟨(q h0).1, h1, h2, h3⟩ h4 h5, hb _ _ ⟨(q h0).2, h1, h2, h3⟩ h4 h5⟩
  · exact ⟨hb _ _ ⟨h0, (q h1).1, h2, h3⟩ h4 h5, hb _ _ ⟨h0, (q h1).2, h2, h3⟩ h4 h5⟩
  · exact ⟨hb _ _ ⟨h0, h1, (q h2).1, h3⟩ h4 h5, hb _ _ ⟨h0, h1, (q h2).2, h3⟩ h4 h5⟩
  · exact ⟨hb _ _ ⟨h0, h1, h2, (q h3).1⟩ h4 h5, hb _ _ ⟨h0, h1, h2, (q h3).2⟩ h4 h5⟩

/-- For the parameters `x`, the solid is small, or some view and motion satisfy the inequalities. -/
def Covered (C : Chart) (x : V5 ℝ) : Prop :=
  (∃ k c, C.small k c = true ∧ InBox k c x) ∨ ∃ t u, ∀ e ∈ C.ineqs t, 0 < e.val x u

theorem run_sound {C : Chart} (hC : C.d.x4 = 0) {x : V5 ℝ} : ∀ (T : Tree) {k c : V5 ℕ}, isBox k c = true → run C T k c = true → InBox k c x → Covered C x
  | .split i l r, k, c, hb, h, hx => by
    simp only [run, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨hi, h1, h2⟩ := h
    obtain ⟨b1, b2⟩ := isBox_split hb hi
    exact (hx.split hi).elim (run_sound hC l b1 h1) (run_sound hC r b2 h2)
  | .small, k, c, _, h, hx => Or.inl ⟨k, c, h, hx⟩
  | .leaf t _ _ _, _, _, hb, h, hx => Or.inr ⟨t, _, fun _ he => leaf_sound hC hb h he hx⟩

/-- **The test is correct.** -/
theorem Ok.sound {C : Chart} (hC : C.d.x4 = 0) {k c : V5 ℕ} (h : Ok C k c) {x : V5 ℝ} (hx : InBox k c x) : Covered C x := by
  obtain ⟨T, hb, h⟩ := h
  exact run_sound hC T hb h hx

/-- The two halves of a box. -/
theorem Ok.split {C : Chart} {k c : V5 ℕ} (i : ℕ) (hi : (isBox k c && Nat.blt i 4) = true) (h1 : Ok C (k.put i (k.at i + 1)) (c.put i (2 * c.at i)))
    (h2 : Ok C (k.put i (k.at i + 1)) (c.put i (2 * c.at i + 1))) : Ok C k c := by
  obtain ⟨l, -, h1⟩ := h1
  obtain ⟨r, -, h2⟩ := h2
  rw [Bool.and_eq_true] at hi
  exact ⟨.split i l r, hi.1, by simp only [run, Bool.and_eq_true]; exact ⟨hi.2, h1, h2⟩⟩

theorem readTree_true : ∀ {f D : ℕ} {K : Tree → ℕ → Bool}, readTree f D K = true → ∃ T D', K T D' = true
  | 0, _, _, h => ⟨_, _, h⟩
  | .succ f, _, _, h => by
    unfold readTree at h
    split at h
    · exact ⟨_, _, h⟩
    · exact ⟨_, _, h⟩
    · obtain ⟨_, _, h⟩ := readTree_true h
      obtain ⟨_, _, h⟩ := readTree_true h
      exact ⟨_, _, h⟩

theorem ok_of_test {C : Chart} {k c : V5 ℕ} (D : ℕ) (h : test C k c D = true) : Ok C k c := by
  obtain ⟨T, _, h⟩ := readTree_true h
  exact ⟨T, (Bool.and_eq_true _ _).mp h⟩

/-! ### The inequalities of the charts -/

section Families
variable {x : V5 ℝ} {u : ℕ → ℝ}

/-- The values of the parts of a family. -/
def parVal (x : V5 ℝ) (u : ℕ → ℝ) (P : Par Expr) : Par ℝ :=
  ⟨P.a.val x u, P.b.val x u, P.ρ.val x u, P.s.val x u, P.m.val x u, P.q.val x u, P.h.val x u, P.g.val x u, P.β.val x u⟩
def val3 (x : V5 ℝ) (u : ℕ → ℝ) (X : Expr × Expr × Expr) : ℝ × ℝ × ℝ := (X.1.val x u, X.2.1.val x u, X.2.2.val x u)
def val4 (x : V5 ℝ) (u : ℕ → ℝ) (X : Expr × Expr × Expr × Expr) : ℝ × ℝ × ℝ × ℝ := (X.1.val x u, val3 x u X.2)

/-- The view and the motion with the numbers `u`. -/
def witOf (u : ℕ → ℝ) : Wit ℝ := ⟨u 0, u 1, u 2, u 3, u 4, u 5, u 6, u 7, u 8⟩

theorem cov_val (P : Par Expr) (f : ℕ) : val3 x u (cov P f) = cov (parVal x u P) f := by
  unfold cov; split <;> simp [val3, parVal]

theorem wall_val (P : Par Expr) (f : ℕ) : (wall P W f).val x u = wall (parVal x u P) (witOf u) f := by
  unfold wall; rw [← cov_val]; simp [val3, W, witOf]

theorem vel_val (X : Expr × Expr × Expr × Expr) : val3 x u (vel (.var 3) W X) = vel x.x3 (witOf u) (val4 x u X) := by
  simp [vel, val3, val4, W, witOf, V5.at]

theorem pair_val (N M : Expr × Expr × Expr) : (pair N M).val x u = pair (val3 x u N) (val3 x u M) := by simp [pair, val3]

theorem row_val (P : Par Expr) (X : Expr × Expr × Expr × Expr) (f g : ℕ) : (row P (vel (.var 3) W X) f g).val x u =
    wall (parVal x u P) (witOf u) g * pair (cov (parVal x u P) f) (vel x.x3 (witOf u) (val4 x u X)) -
      wall (parVal x u P) (witOf u) f * pair (cov (parVal x u P) g) (vel x.x3 (witOf u) (val4 x u X)) := by
  unfold row; rw [Expr.val_sub, Expr.val_mul, Expr.val_mul, wall_val, wall_val, pair_val, pair_val, cov_val, cov_val, vel_val]

theorem mem_rowOf {P : Par Expr} {fr : ℕ → Bool} {M : Expr × Expr × Expr} {f g : ℕ} {l : List Expr} :
    (∀ e ∈ l, e ∈ rowOf P fr M f g l) ∧ (fr f = true → fr g = false → row P M f g ∈ rowOf P fr M f g l) ∧
      (fr g = true → fr f = false → row P M g f ∈ rowOf P fr M f g l) := by
  unfold rowOf
  cases hf : fr f <;> cases hg : fr g <;> simp +contextual

theorem mem_rows {F : Family Expr} {fr : ℕ → Bool} {l : List Expr} : ∀ n, (∀ e ∈ l, e ∈ rows F fr l n) ∧ ∀ v < n, ∀ f g : ℕ,
    (f = (F.faces v).1 ∨ f = (F.faces v).2.1 ∨ f = (F.faces v).2.2) → (g = (F.faces v).1 ∨ g = (F.faces v).2.1 ∨ g = (F.faces v).2.2) →
    fr f = true → fr g = false → row F.par (vel (.var 3) W (F.vert v)) f g ∈ rows F fr l n
  | 0 => ⟨fun _ h => h, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := mem_rows (F := F) (fr := fr) (l := l) n
    refine ⟨fun e he => mem_rowOf.1 _ (mem_rowOf.1 _ (mem_rowOf.1 _ (h1 e he))), fun v hv f g hf hg hfr hgr => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
    · exact mem_rowOf.1 _ (mem_rowOf.1 _ (mem_rowOf.1 _ (h2 v hv f g hf hg hfr hgr)))
    · rcases hf with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl
      · rw [hfr] at hgr; exact absurd hgr (by decide)
      · exact mem_rowOf.2.1 hfr hgr
      · exact mem_rowOf.1 _ (mem_rowOf.1 _ (mem_rowOf.2.1 hfr hgr))
      · exact mem_rowOf.2.2 hfr hgr
      · rw [hfr] at hgr; exact absurd hgr (by decide)
      · exact mem_rowOf.1 _ (mem_rowOf.2.1 hfr hgr)
      · exact mem_rowOf.1 _ (mem_rowOf.1 _ (mem_rowOf.2.2 hfr hgr))
      · exact mem_rowOf.1 _ (mem_rowOf.2.2 hfr hgr)
      · rw [hfr] at hgr; exact absurd hgr (by decide)

theorem mem_walls {P : Par Expr} {fr : ℕ → Bool} : ∀ n, ∀ f < n, (match fr f with | true => wall P W f | false => ((0 : ℤ) : Expr) - wall P W f) ∈ walls P fr n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, f, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact List.mem_cons_of_mem _ (mem_walls n f h)
    · exact List.mem_cons_self

/-- The inequalities of a chart, for the view and the motion with the numbers `u`. -/
theorem free_of_ineqs {C : Chart} {t : ℕ} (h : ∀ e ∈ C.ineqs t, 0 < e.val x u) :
    (∀ f < 7, if C.front t f then 0 < wall (parVal x u C.F.par) (witOf u) f else wall (parVal x u C.F.par) (witOf u) f < 0) ∧
    ∀ v < 10, ∀ f g : ℕ, (f = (C.F.faces v).1 ∨ f = (C.F.faces v).2.1 ∨ f = (C.F.faces v).2.2) →
      (g = (C.F.faces v).1 ∨ g = (C.F.faces v).2.1 ∨ g = (C.F.faces v).2.2) → C.front t f = true → C.front t g = false →
      wall (parVal x u C.F.par) (witOf u) f * pair (cov (parVal x u C.F.par) g) (vel x.x3 (witOf u) (val4 x u (C.F.vert v))) -
        wall (parVal x u C.F.par) (witOf u) g * pair (cov (parVal x u C.F.par) f) (vel x.x3 (witOf u) (val4 x u (C.F.vert v))) < 0 := by
  have h' : ∀ e ∈ rows C.F (C.front t) (walls C.F.par (C.front t) 7) 10, 0 < e.val x u := fun e he => by
    have := h _ (List.mem_map_of_mem he); rwa [Expr.val_lift] at this
  refine ⟨fun f hf => ?_, fun v hv f g hf hg hfr hgr => ?_⟩
  · have h1 := h' _ ((mem_rows 10).1 _ (mem_walls 7 f hf))
    cases hfr : C.front t f with
    | true => rw [hfr] at h1; dsimp only at h1; rw [wall_val] at h1; simpa using h1
    | false => rw [hfr] at h1; dsimp only at h1; rw [Expr.val_sub, wall_val, Expr.val_intCast] at h1; simpa using h1
  · have h1 := h' _ ((mem_rows 10).2 v hv f g hf hg hfr hgr)
    rw [row_val] at h1; linarith

end Families

end CompactSevenFaces

end
