module

public import Compact.PolyDigits

@[expose] public section

/-!
# Large integers that stand for polynomials

At a point `x` of a box, with `den x = (lo + hi y) / (1 + y)`: `Rep K d c N F` says that there is an integer polynomial `p` in five variables with

* `p(Y) = N`, for the large integers `Y`;
* `p(y) = W ^ d F`, for the real numbers `y`, where `W = den (1 + y)`;
* degree at most `d`, and sum of the absolute values of the coefficients at most `c μ(d)`.

The rules follow the arithmetic of the checker. At the end, `Rep.nonneg`: if `N` passes the test then `F ≥ 0`.
-/

namespace Compact.Local

open MvPolynomial

/-! ### Degrees -/

theorem Deg.at_add (d e : Deg) (i : ℕ) : (d.add e).at i = d.at i + e.at i := by
  unfold V5.at; split <;> rfl

theorem Deg.at_sub (d e : Deg) (i : ℕ) : (d.sub e).at i = d.at i - e.at i := by
  unfold V5.at; split <;> rfl

theorem Deg.ext' {d e : Deg} (h : ∀ i : Fin 5, d.at i = e.at i) : d = e := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := d
  obtain ⟨e0, e1, e2, e3, e4⟩ := e
  have h0 : d0 = e0 := h 0
  have h1 : d1 = e1 := h 1
  have h2 : d2 = e2 := h 2
  have h3 : d3 = e3 := h 3
  have h4 : d4 = e4 := h 4
  subst h0 h1 h2 h3 h4; rfl

theorem Deg.le_iff {d e : Deg} (h : d.le e = true) (i : Fin 5) : d.at i ≤ e.at i := by
  unfold Deg.le at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  fin_cases i <;> assumption

theorem Deg.add_sub {d e : Deg} (h : d.le e = true) : d.add (e.sub d) = e :=
  Deg.ext' fun i => by rw [Deg.at_add, Deg.at_sub]; exact Nat.add_sub_cancel' (Deg.le_iff h i)

theorem Deg.u_add (i j k : ℕ) : (Deg.u i j).add (Deg.u i k) = Deg.u i (j + k) := by
  unfold Deg.u V5.put; split <;> rfl

/-! ### The context -/

/-- A point of a box, and the large integers. -/
structure Ctx where
  (lo hi : V5 ℤ)
  (den B : V5 ℕ)
  (Y : V5 ℤ)
  (y x : V5 ℝ)
  hx : ∀ i : Fin 5, (den.at i : ℝ) * (1 + y.at i) * x.at i = lo.at i + hi.at i * y.at i
  hy : ∀ i : Fin 5, 0 ≤ y.at i
  hl : ∀ i : Fin 5, (lo.at i).natAbs ≤ B.at i
  hh : ∀ i : Fin 5, (hi.at i).natAbs ≤ B.at i
  hd : ∀ i : Fin 5, 0 < den.at i
  hB : ∀ i : Fin 5, den.at i ≤ B.at i

variable (K : Ctx)

/-- `∏ (den_i (1 + y_i)) ^ d_i`. -/
noncomputable def Ctx.W (d : Deg) : ℝ := ∏ i : Fin 5, ((K.den.at i : ℝ) * (1 + K.y.at i)) ^ d.at i

/-- `∏ (2 B_i) ^ d_i`: a bound for the coefficients of a monomial with the denominators `W ^ d`. -/
def Ctx.m (d : Deg) : ℕ := ∏ i : Fin 5, (2 * K.B.at i) ^ d.at i

theorem Ctx.W_add (d e : Deg) : K.W (d.add e) = K.W d * K.W e := by
  unfold Ctx.W; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Deg.at_add, pow_add]

theorem Ctx.m_add (d e : Deg) : K.m (d.add e) = K.m d * K.m e := by
  unfold Ctx.m; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Deg.at_add, pow_add]

theorem Ctx.W_pos (d : Deg) : 0 < K.W d :=
  Finset.prod_pos fun i _ => pow_pos (mul_pos (by exact_mod_cast K.hd i) (by have := K.hy i; linarith)) _

theorem Ctx.m_eq (d : Deg) : K.m d = mu K.B d := by
  unfold Ctx.m; rw [Fin.prod_univ_five]; rfl

/-- The integer `N` stands for the real number `F`: there is a polynomial `p` as described at the beginning. -/
def Rep (d : Deg) (c : ℕ) (N : ℤ) (F : ℝ) : Prop :=
  ∃ p : P5, eval (fun i : Fin 5 => K.Y.at i) p = N ∧ aeval (fun i : Fin 5 => K.y.at i) p = K.W d * F ∧ (∀ i : Fin 5, p.degreeOf i ≤ d.at i) ∧
    nrm p ≤ c * K.m d

variable {K} {d d' : Deg} {c c' : ℕ} {N N' : ℤ} {F F' : ℝ}

theorem Rep.mono (h : Rep K d c N F) (hc : c ≤ c') : Rep K d c' N F := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  exact ⟨p, h1, h2, h3, h4.trans (Nat.mul_le_mul_right _ hc)⟩

theorem Rep.of_eq (h : Rep K d c N F) (hF : F = F') : Rep K d c N F' := hF ▸ h

theorem Rep.zero : Rep K d 0 0 0 := ⟨0, by simp, by simp, fun i => by simp, by simp [nrm_zero]⟩

theorem Rep.add (h : Rep K d c N F) (h' : Rep K d c' N' F') : Rep K d (c + c') (Int.add N N') (F + F') := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  obtain ⟨p', h1', h2', h3', h4'⟩ := h'
  refine ⟨p + p', by rw [map_add, h1, h1']; rfl, by rw [map_add, h2, h2']; ring, fun i => (degreeOf_add_le _ _ _).trans (max_le (h3 i) (h3' i)), ?_⟩
  exact (nrm_add_le _ _).trans (by rw [add_mul]; exact Nat.add_le_add h4 h4')

theorem Rep.neg (h : Rep K d c N F) : Rep K d c (Int.neg N) (-F) := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  refine ⟨-p, by rw [map_neg, h1]; rfl, by rw [map_neg, h2]; ring, fun i => ?_, by rwa [nrm_neg]⟩
  have : (-p).degreeOf i = p.degreeOf i := by simp only [degreeOf_eq_sup, support_neg]
  rw [this]; exact h3 i

theorem Rep.sub (h : Rep K d c N F) (h' : Rep K d c' N' F') : Rep K d (c + c') (Int.sub N N') (F - F') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem Rep.mul (h : Rep K d c N F) (h' : Rep K d' c' N' F') : Rep K (d.add d') (c * c') (Int.mul N N') (F * F') := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  obtain ⟨p', h1', h2', h3', h4'⟩ := h'
  refine ⟨p * p', by rw [map_mul, h1, h1']; rfl, by rw [map_mul, h2, h2', Ctx.W_add]; ring,
    fun i => (degreeOf_mul_le _ _ _).trans (by rw [Deg.at_add]; exact Nat.add_le_add (h3 i) (h3' i)), ?_⟩
  refine (nrm_mul_le _ _).trans ?_
  calc _ ≤ (c * K.m d) * (c' * K.m d') := Nat.mul_le_mul h4 h4'
    _ = _ := by rw [Ctx.m_add]; ring

theorem Rep.smul (a : ℤ) (h : Rep K d c N F) : Rep K d (a.natAbs * c) (Int.mul a N) (a * F) := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  refine ⟨C a * p, by rw [map_mul, h1, eval_C]; rfl, by rw [map_mul, h2, aeval_C]; simp only [algebraMap_int_eq, eq_intCast]; ring,
    fun i => (degreeOf_C_mul_le _ _ _).trans (h3 i), ?_⟩
  refine (nrm_mul_le _ _).trans ?_
  calc _ ≤ a.natAbs * (c * K.m d) := Nat.mul_le_mul (nrm_C_le a) h4
    _ = _ := by ring

/-- A constant times a number: the bound may be larger. -/
theorem Rep.smul' {a : ℤ} {A : ℕ} (ha : a.natAbs ≤ A) (h : Rep K d c N F) : Rep K d (A * c) (Int.mul a N) (a * F) :=
  (h.smul a).mono (Nat.mul_le_mul_right _ ha)

/-- **The end.** The digits can be for a larger degree. -/
theorem Rep.nonneg {b : ℕ} (hb : 0 < b) (hd : d.le d' = true) (hY : K.Y = ys b d') (h : Rep K d c N F) (hc : c * K.m d < 2 ^ (b - 1))
    (hp : pos (mask b d'.size) N = true) : 0 ≤ F := by
  obtain ⟨p, h1, h2, h3, h4⟩ := h
  rw [← h1, hY] at hp
  have h5 := aeval_nonneg (coeff_nonneg_of_pos hb (fun i => (h3 i).trans (Deg.le_iff hd i)) (h4.trans_lt hc) hp) K.hy
  rw [h2] at h5
  exact nonneg_of_mul_nonneg_right h5 (K.W_pos d)

/-! ### Monomials -/

theorem pw_eq (x : ℤ) (k : ℕ) : pw x k = x ^ k := by
  unfold pw
  cases k with
  | zero => exact (pow_zero x).symm
  | succ k =>
    show (Nat.rec x (fun _ y => Int.mul y x) k : ℤ) = _
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← ih]; rfl

theorem Deg.at_u (i j : Fin 5) (k : ℕ) : (Deg.u i k).at j = if i = j then k else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem Ctx.W_u (i : Fin 5) (k : ℕ) : K.W (Deg.u i k) = ((K.den.at i : ℝ) * (1 + K.y.at i)) ^ k := by
  unfold Ctx.W
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [Deg.at_u]; simp [hj.symm]) (fun h => absurd (Finset.mem_univ _) h), Deg.at_u]; simp

theorem Ctx.m_u (i : Fin 5) (k : ℕ) : K.m (Deg.u i k) = (2 * K.B.at i) ^ k := by
  unfold Ctx.m
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [Deg.at_u]; simp [hj.symm]) (fun h => absurd (Finset.mem_univ _) h), Deg.at_u]; simp

theorem degreeOf_lin (i j : Fin 5) (a b : ℤ) : (C a + C b * X i : P5).degreeOf j ≤ (Deg.u i 1).at j := by
  classical
  refine (degreeOf_add_le _ _ _).trans (max_le (by rw [degreeOf_C]; exact Nat.zero_le _) ((degreeOf_C_mul_le _ _ _).trans ?_))
  rw [Deg.at_u]
  by_cases h : i = j
  · subst h; simp
  · rw [degreeOf_X]; simp [Ne.symm h]

theorem nrm_lin (i : Fin 5) (a b : ℤ) : nrm (C a + C b * X i : P5) ≤ a.natAbs + b.natAbs :=
  (nrm_add_le _ _).trans (Nat.add_le_add (nrm_C_le a) ((nrm_mul_le _ _).trans (by
    calc _ ≤ b.natAbs * 1 := Nat.mul_le_mul (nrm_C_le b) (nrm_X_le i)
      _ = _ := mul_one _)))

theorem Rep.pt (i : Fin 5) : Rep K (Deg.u i 1) 1 (K.lo.at i + K.hi.at i * K.Y.at i) (K.x.at i) := by
  refine ⟨C (K.lo.at i) + C (K.hi.at i) * X i, by simp, ?_, fun j => degreeOf_lin _ _ _ _, ?_⟩
  · rw [Ctx.W_u, pow_one, K.hx i]; simp
  · refine (nrm_lin _ _ _).trans ?_
    rw [Ctx.m_u, pow_one]; have := K.hl i; have := K.hh i; omega

theorem Rep.wt1 (i : Fin 5) : Rep K (Deg.u i 1) 1 ((K.den.at i : ℤ) * (1 + K.Y.at i)) 1 := by
  refine ⟨C (K.den.at i : ℤ) + C (K.den.at i : ℤ) * X i, by simp; ring, ?_, fun j => degreeOf_lin _ _ _ _, ?_⟩
  · rw [Ctx.W_u, pow_one]; simp; ring
  · refine (nrm_lin _ _ _).trans ?_
    rw [Ctx.m_u, pow_one, Int.natAbs_natCast]; have := K.hB i; omega

theorem Rep.one : Rep K ⟨0, 0, 0, 0, 0⟩ 1 1 1 := by
  refine ⟨C 1, by simp, ?_, fun j => by simp, ?_⟩
  · have : K.W ⟨0, 0, 0, 0, 0⟩ = 1 := by unfold Ctx.W; rw [Fin.prod_univ_five]; show _ ^ 0 * _ ^ 0 * _ ^ 0 * _ ^ 0 * _ ^ 0 = _; simp
    rw [this]; simp
  · have : K.m ⟨0, 0, 0, 0, 0⟩ = 1 := by unfold Ctx.m; rw [Fin.prod_univ_five]; show _ ^ 0 * _ ^ 0 * _ ^ 0 * _ ^ 0 * _ ^ 0 = _; simp
    rw [this]; exact nrm_C_le 1

theorem Rep.pow {i : ℕ} (h : Rep K (Deg.u i 1) 1 N F) : ∀ k, Rep K (Deg.u i k) 1 (N ^ k) (F ^ k)
  | 0 => by
    have : Deg.u i 0 = ⟨0, 0, 0, 0, 0⟩ := by unfold Deg.u V5.put; split <;> rfl
    rw [this, pow_zero, pow_zero]; exact Rep.one
  | k + 1 => by
    have := (Rep.pow h k).mul h
    rw [Deg.u_add, mul_one] at this
    rw [pow_succ, pow_succ]; exact this

theorem Rep.fac (i : Fin 5) {D e : ℕ} (he : e ≤ D) :
    Rep K (Deg.u i D) 1 (fac ((pts K.lo K.hi K.Y).at i) ((wts K.den K.Y).at i) D e) (K.x.at i ^ e) := by
  have h1 := ((Rep.pt (K := K) i).pow e).mul ((Rep.wt1 (K := K) i).pow (D - e))
  rw [Deg.u_add, Nat.add_sub_cancel' he, one_pow, mul_one, mul_one] at h1
  have e1 : (pts K.lo K.hi K.Y).at i = K.lo.at i + K.hi.at i * K.Y.at i := by fin_cases i <;> rfl
  have e2 : (wts K.den K.Y).at i = (K.den.at i : ℤ) * (1 + K.Y.at i) := by fin_cases i <;> rfl
  unfold Local.fac
  rw [pw_eq, pw_eq, e1, e2]
  exact h1

/-- The value of a monomial. -/
def mon (x : V5 ℝ) (e : Deg) : ℝ := x.x0 ^ e.x0 * x.x1 ^ e.x1 * x.x2 ^ e.x2 * x.x3 ^ e.x3 * x.x4 ^ e.x4

/-- The homogeneous coordinates of the point. -/
abbrev Ctx.P (K : Ctx) : V5 ℤ := pts K.lo K.hi K.Y
/-- The weights of the point: its denominators. -/
abbrev Ctx.Q (K : Ctx) : V5 ℤ := wts K.den K.Y

theorem Rep.hom {e : Deg} (he : e.le d = true) : Rep K d 1 (hom K.P K.Q d e) (mon K.x e) := by
  have h := fun i => Deg.le_iff he i
  have h0 : Rep K (Deg.u 0 d.x0) 1 (Local.fac K.P.x0 K.Q.x0 d.x0 e.x0) (K.x.x0 ^ e.x0) := Rep.fac 0 (h 0)
  have h1 : Rep K (Deg.u 1 d.x1) 1 (Local.fac K.P.x1 K.Q.x1 d.x1 e.x1) (K.x.x1 ^ e.x1) := Rep.fac 1 (h 1)
  have h2 : Rep K (Deg.u 2 d.x2) 1 (Local.fac K.P.x2 K.Q.x2 d.x2 e.x2) (K.x.x2 ^ e.x2) := Rep.fac 2 (h 2)
  have h3 : Rep K (Deg.u 3 d.x3) 1 (Local.fac K.P.x3 K.Q.x3 d.x3 e.x3) (K.x.x3 ^ e.x3) := Rep.fac 3 (h 3)
  have h4 : Rep K (Deg.u 4 d.x4) 1 (Local.fac K.P.x4 K.Q.x4 d.x4 e.x4) (K.x.x4 ^ e.x4) := Rep.fac 4 (h 4)
  have h5 := (((h0.mul h1).mul h2).mul h3).mul h4
  have hd : ((((Deg.u 0 d.x0).add (Deg.u 1 d.x1)).add (Deg.u 2 d.x2)).add (Deg.u 3 d.x3)).add (Deg.u 4 d.x4) = d :=
    Deg.ext' fun i => by simp only [Deg.at_add]; fin_cases i <;> simp [Deg.u, V5.put, V5.at]
  rw [hd] at h5
  unfold Local.hom mon
  simpa only [mul_one] using h5

theorem Deg.zero_le (d : Deg) : Deg.le ⟨0, 0, 0, 0, 0⟩ d = true := by
  simp [Deg.le]

theorem Deg.le_refl (d : Deg) : d.le d = true := by simp [Deg.le]

theorem Rep.wt0 : Rep K d 1 (wt K.P K.Q d) 1 := (Rep.hom (Deg.zero_le d)).of_eq (by simp [mon])

/-- Multiply by a power of the weights, to get the degree `d'`. -/
theorem Rep.pad (hd : d.le d' = true) (h : Rep K d c N F) : Rep K d' c (Int.mul (wt K.P K.Q (d'.sub d)) N) F := by
  have h1 := (Rep.wt0 (K := K) (d := d'.sub d)).mul h
  have e : (d'.sub d).add d = d' := by
    rw [← Deg.add_sub hd]; exact Deg.ext' fun i => by simp only [Deg.at_add, Deg.at_sub]; omega
  rw [e, one_mul, one_mul] at h1; exact h1

/-! ### Lists of terms -/

/-- Coordinate `k` of the vector of a list of terms at `x`. -/
def evTR (x : V5 ℝ) (k : ℕ) : List Term → ℝ
  | [] => 0
  | t :: l => t.v k * mon x t.e + evTR x k l

/-- The value of a sum of terms. -/
def evSR (x : V5 ℝ) : List STerm → ℝ
  | [] => 0
  | t :: l => t.c * mon x t.e + evSR x l

theorem Term.v_le (t : Term) (k : ℕ) : (t.v k).natAbs ≤ t.v0.natAbs + (t.v1.natAbs + t.v2.natAbs) := by
  unfold Term.v; split <;> omega

theorem Rep.evT (k : ℕ) : ∀ {l : List Term}, allT (fun t => t.e.le d) l = true → Rep K d (sumT l) (evT K.P K.Q d k l) (evTR K.x k l)
  | [], _ => Rep.zero
  | t :: l, h => by
    simp only [allT, Bool.and_eq_true] at h
    have h1 := ((Rep.hom (K := K) h.1).smul' (Term.v_le t k)).add (Rep.evT k h.2)
    rw [mul_one] at h1; exact h1

theorem Rep.evS : ∀ {l : List STerm}, allS (fun t => t.e.le d) l = true → Rep K d (sumS l) (evS K.P K.Q d l) (evSR K.x l)
  | [], _ => Rep.zero
  | t :: l, h => by
    simp only [allS, Bool.and_eq_true] at h
    have h1 := ((Rep.hom (K := K) h.1).smul t.c).add (Rep.evS h.2)
    rw [mul_one] at h1; exact h1

end Compact.Local

end
