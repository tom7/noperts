module

public import MathlibSubset
public import SeptopertFamilyKernel.Rays

/-!
# The Bernstein coefficients of a leaf and the solid

`packsG M G` are the numbers for the Bernstein coefficients in the list `G`. So `packsG M grid` are the numbers of the checker, and `packsG M [g]` has only the
coefficient `g`. The combination `E t` of the 27 coefficients of a polynomial is its value at the point `t` of the cube; all weights are nonnegative.

`Rp M t n c x D` says all that we need of one factor `D`: its digits are its values for the single coefficients, they are at most `c`, and `E t` gives `x`.
-/

@[expose] public section

namespace NearSept.Kernel
open NearSept.Cube Minimality SymOpen SymReq
attribute [local instance] Classical.propDecidable

/-! ## Bernstein coefficients -/

/-- The quadratic polynomial with the Bernstein coefficients `h 0`, `h 1`, `h 2` on `[-1, 1]`. -/
noncomputable def E1 (s : ℝ) (h : ℕ → ℝ) : ℝ := (1 - s) ^ 2 / 4 * h 0 + (1 - s ^ 2) / 2 * h 1 + (1 + s) ^ 2 / 4 * h 2

/-- The value at `t` of the polynomial with the 27 Bernstein coefficients `f`. -/
noncomputable def E (t : Fin 3 → ℝ) (f : ℕ × ℕ × ℕ → ℝ) : ℝ := E1 (t 0) fun a => E1 (t 1) fun b => E1 (t 2) fun c => f (a, b, c)

theorem E_add (t : Fin 3 → ℝ) (f g : ℕ × ℕ × ℕ → ℝ) : E t (fun x => f x + g x) = E t f + E t g := by
  unfold E E1; ring

theorem E_mul (t : Fin 3 → ℝ) (c : ℝ) (f : ℕ × ℕ × ℕ → ℝ) : E t (fun x => c * f x) = c * E t f := by
  unfold E E1; ring

theorem E_const (t : Fin 3 → ℝ) (c : ℝ) : E t (fun _ => c) = c := by
  unfold E E1; ring

theorem E_neg (t : Fin 3 → ℝ) (f : ℕ × ℕ × ℕ → ℝ) : E t (fun x => -f x) = -E t f := by
  unfold E E1; ring

theorem E1_mono {s : ℝ} (hs : |s| ≤ 1) {h h' : ℕ → ℝ} (H : ∀ i < 3, h i ≤ h' i) : E1 s h ≤ E1 s h' := by
  have h1 : 0 ≤ (1 - s ^ 2) / 2 := by have := (sq_le_one_iff_abs_le_one s).mpr hs; linarith
  unfold E1
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (H 0 (by norm_num)) (by positivity)) (mul_le_mul_of_nonneg_left (H 1 (by norm_num)) h1))
    (mul_le_mul_of_nonneg_left (H 2 (by norm_num)) (by positivity))

theorem mem_grid {a b c : ℕ} (ha : a < 3) (hb : b < 3) (hc : c < 3) : (a, b, c) ∈ grid := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

theorem E_congr {t : Fin 3 → ℝ} {f g : ℕ × ℕ × ℕ → ℝ} (h : ∀ x ∈ grid, f x = g x) : E t f = E t g := by
  have E1_congr : ∀ (s : ℝ) {h h' : ℕ → ℝ}, (∀ i < 3, h i = h' i) → E1 s h = E1 s h' := fun s h h' H => by
    unfold E1; rw [H 0 (by norm_num), H 1 (by norm_num), H 2 (by norm_num)]
  exact E1_congr _ fun a ha => E1_congr _ fun b hb => E1_congr _ fun d hd => h _ (mem_grid ha hb hd)

theorem pz_congr {α : Type*} {f g : α → ℤ} : ∀ {L : List α}, (∀ a ∈ L, f a = g a) → pz f L = pz g L
  | [], _ => rfl
  | a :: L, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    rw [pz, pz, h1, pz_congr h2]

theorem E_ge {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) {f : ℕ × ℕ × ℕ → ℝ} {c : ℝ} (h : ∀ g ∈ grid, c ≤ f g) : c ≤ E t f := by
  rw [← E_const t c]
  exact E1_mono (ht 0) fun a ha => E1_mono (ht 1) fun b hb => E1_mono (ht 2) fun d hd => h _ (mem_grid ha hb hd)

/-! ## The numbers of a cube -/

/-- The five affine functions of a cube. -/
def afs (M : Mem) : List Af := [.of M.a, .of M.b, .of M.c, .of M.d, .of M.h]

/-- The packs of a cube, for the coefficients in the list `G`. -/
def packsG (M : Mem) (G : List (ℕ × ℕ × ℕ)) : Packs := ⟨(afs M).map fun u => digs u.at G, (afs M).map fun u => (afs M).map fun v => digs (u.mul v) G⟩

/-- The packs of a cube. -/
def packsOf (M : Mem) : Packs := packsG M grid

/-- The Bernstein coefficients are small: the test for one of them. -/
def smallD (n : ℕ) (u : Df) : Bool := Nat.ble u.p (u.m.add n) && Nat.ble u.m (u.p.add n)

/-- All Bernstein coefficients of a cube are small: `2 ^ 27` for the numbers `nᵢ`, and `2 ^ 54` for the products. -/
def small (M : Mem) : Bool := (afs M).all (fun u => grid.all fun x => smallD (2 ^ 27) (u.at x.1 x.2.1 x.2.2)) &&
  (afs M).all fun u => (afs M).all fun v => grid.all fun x => smallD (2 ^ 54) (u.mul v x.1 x.2.1 x.2.2)

theorem small_member : ∀ c ∈ centres, small (member c) = true := by decide +kernel

theorem smallD_spec {n : ℕ} {u : Df} (h : smallD n u = true) : |zz u| ≤ n := by
  unfold smallD at h
  rw [Bool.and_eq_true] at h
  have h1 : u.p ≤ u.m + n := Nat.le_of_ble_eq_true h.1
  have h2 : u.m ≤ u.p + n := Nat.le_of_ble_eq_true h.2
  rw [abs_le, zz]; constructor <;> omega

/-- The affine function with the number `n`. -/
def lf (M : Mem) : ℕ → L4
  | 0 => M.a
  | 1 => M.b
  | 2 => M.c
  | 3 => M.d
  | _ => M.h

theorem xn_lt (v k : ℕ) : xn v k < 5 := by
  unfold xn
  repeat' split
  all_goals norm_num

theorem lf_mem (M : Mem) {n : ℕ} (h : n < 5) : Af.of (lf M n) ∈ afs M := by
  interval_cases n <;> simp [lf, afs]

theorem lin_eq (M : Mem) (G : List (ℕ × ℕ × ℕ)) (v k : ℕ) : (packsG M G).lin v k = digs (Af.of (lf M (xn v k))).at G := by
  have h := xn_lt v k
  unfold Packs.lin
  generalize xn v k = n at *
  interval_cases n <;> rfl

theorem mul_eq (M : Mem) (G : List (ℕ × ℕ × ℕ)) (v k v' k' : ℕ) :
    (packsG M G).mul v k v' k' = digs ((Af.of (lf M (xn v k))).mul (Af.of (lf M (xn v' k')))) G := by
  have h := xn_lt v k
  have h' := xn_lt v' k'
  unfold Packs.mul
  generalize xn v k = n at *
  generalize xn v' k' = n' at *
  interval_cases n <;> interval_cases n' <;> rfl

theorem digs_spec {f : ℕ → ℕ → ℕ → Df} : ∀ {G : List (ℕ × ℕ × ℕ)}, (∀ x ∈ G, |zz (f x.1 x.2.1 x.2.2)| ≤ 2 ^ 54) →
    (digs f G : ℤ) = pz (fun x => zz (f x.1 x.2.1 x.2.2) + 2 ^ 55) G ∧ digs f G ≤ 2 ^ 56 * pk 112 (fun _ => 1) G
  | [], _ => ⟨rfl, Nat.zero_le _⟩
  | x :: G, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    obtain ⟨h3, h4⟩ := digs_spec h2
    rw [abs_le, zz] at h1
    have e : digs f (x :: G) = digs f G * 2 ^ 112 + ((f x.1 x.2.1 x.2.2).p + 2 ^ 55 - (f x.1 x.2.1 x.2.2).m) := rfl
    have e' : (((f x.1 x.2.1 x.2.2).p + 2 ^ 55 - (f x.1 x.2.1 x.2.2).m : ℕ) : ℤ) = zz (f x.1 x.2.1 x.2.2) + 2 ^ 55 := by unfold zz; omega
    rw [e, pz, pk]
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_add, e', Nat.cast_mul, h3]; push_cast; ring
    · unfold zz at e'; omega

/-- The value of an affine function, from its Bernstein coefficients. -/
theorem E_at (t : Fin 3 → ℝ) (u : L4) : E t (fun g => ((zz ((Af.of u).at g.1 g.2.1 g.2.2) : ℤ) : ℝ)) = u.ev t := by
  simp only [E, E1, Af.at, Af.of, Df.sg, zz_add, zz_neg, zz_zero, zz_ofInt, L4.ev]
  push_cast; ring

/-- The value of a product, from its Bernstein coefficients. -/
theorem E_prod (t : Fin 3 → ℝ) (u v : L4) : E t (fun g => ((zz ((Af.of u).mul (Af.of v) g.1 g.2.1 g.2.2) : ℤ) : ℝ)) = u.ev t * v.ev t := by
  simp only [E, E1, Af.mul, Df.sq, Af.at, Af.of, Df.sg, zz_add, zz_mul, zz_neg, zz_zero, zz_ofInt, L4.ev]
  push_cast; ring

/-! ## Factors -/

/-- `Rp M t n c x D`: the digits of `D` are its values for the single coefficients; they are at most `c`; both parts of `D` are at most `n 2 ^ 56` in each digit;
the value at `t` is `x`. -/
structure Rp (M : Mem) (t : Fin 3 → ℝ) (n : ℕ) (c : ℤ) (x : ℝ) (D : Packs → Df) : Prop where
  rep : zz (D (packsOf M)) = pz (fun g => zz (D (packsG M [g]))) grid
  le : (D (packsOf M)).p ≤ n * 2 ^ 56 * one27 ∧ (D (packsOf M)).m ≤ n * 2 ^ 56 * one27
  dig : ∀ g ∈ grid, |zz (D (packsG M [g]))| ≤ c
  ev : E t (fun g => ((zz (D (packsG M [g])) : ℤ) : ℝ)) = x

/-- The coordinate `k` of the vertex `v` of the solid. -/
noncomputable def X (M : Mem) (t : Fin 3 → ℝ) (v k : ℕ) : ℝ := (lf M (xn v k)).ev t

variable {M : Mem} {t : Fin 3 → ℝ} {n n' : ℕ} {c c' : ℤ} {x y : ℝ} {D D' : Packs → Df}

theorem Rp.add (h : Rp M t n c x D) (h' : Rp M t n' c' y D') : Rp M t (n + n') (c + c') (x + y) fun T => (D T).add (D' T) where
  rep := by simp only [zz_add]; rw [pz_add, h.rep, h'.rep]
  le := by
    rw [Nat.add_mul, Nat.add_mul]
    exact ⟨Nat.add_le_add h.le.1 h'.le.1, Nat.add_le_add h.le.2 h'.le.2⟩
  dig g hg := by rw [zz_add]; exact (abs_add_le _ _).trans (add_le_add (h.dig g hg) (h'.dig g hg))
  ev := by simp only [zz_add, Int.cast_add]; rw [E_add, h.ev, h'.ev]

theorem Rp.neg (h : Rp M t n c x D) : Rp M t n c (-x) fun T => (D T).neg where
  rep := by
    simp only [zz_neg]
    rw [h.rep]
    have := pz_mul (-1) (fun g => zz (D (packsG M [g]))) grid
    simp only [neg_one_mul] at this
    exact this.symm
  le := ⟨h.le.2, h.le.1⟩
  dig g hg := by rw [zz_neg, abs_neg]; exact h.dig g hg
  ev := by simp only [zz_neg, Int.cast_neg]; rw [E_neg, h.ev]

theorem Rp.zero (hc : 0 ≤ c) : Rp M t n c 0 fun _ => .zero where
  rep := by decide +kernel
  le := ⟨Nat.zero_le _, Nat.zero_le _⟩
  dig g hg := by rw [zz_zero, abs_zero]; exact hc
  ev := by simp only [zz_zero, Int.cast_zero]; exact E_const t 0

theorem Rp.mono (h : Rp M t n c x D) (hn : n ≤ n') (hc : c ≤ c') : Rp M t n' c' x D where
  rep := h.rep
  le := by
    have : n * 2 ^ 56 * one27 ≤ n' * 2 ^ 56 * one27 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
    exact ⟨h.le.1.trans this, h.le.2.trans this⟩
  dig g hg := (h.dig g hg).trans hc
  ev := h.ev

/-- The difference of two numbers. -/
theorem rp_sub {f f' : ℕ → ℕ → ℕ → Df} {c : ℤ} (hc : c ≤ 2 ^ 54) (hf : ∀ g ∈ grid, |zz (f g.1 g.2.1 g.2.2)| ≤ c) (hf' : ∀ g ∈ grid, |zz (f' g.1 g.2.1 g.2.2)| ≤ c)
    (ef : E t (fun g => ((zz (f g.1 g.2.1 g.2.2) : ℤ) : ℝ)) = x) (ef' : E t (fun g => ((zz (f' g.1 g.2.1 g.2.2) : ℤ) : ℝ)) = y)
    (h : ∀ G, D (packsG M G) = ⟨digs f G, digs f' G⟩) : Rp M t 1 (2 * c) (x - y) D := by
  have one : ∀ g ∈ grid, zz (D (packsG M [g])) = zz (f g.1 g.2.1 g.2.2) - zz (f' g.1 g.2.1 g.2.2) := fun g hg => by
    have h1 := (digs_spec (f := f) (G := [g]) (by simpa using (hf g hg).trans hc)).1
    have h2 := (digs_spec (f := f') (G := [g]) (by simpa using (hf' g hg).trans hc)).1
    rw [h, zz, h1, h2]; simp [pz]
  have h1 := digs_spec (f := f) (G := grid) fun g hg => (hf g hg).trans hc
  have h2 := digs_spec (f := f') (G := grid) fun g hg => (hf' g hg).trans hc
  refine ⟨?_, ?_, fun g hg => ?_, ?_⟩
  · rw [packsOf, h, zz, h1.1, h2.1, sub_eq_iff_eq_add, ← pz_add]
    refine pz_congr fun g hg => ?_
    rw [one g hg]; ring
  · rw [packsOf, h, one_mul]; exact ⟨h1.2, h2.2⟩
  · rw [one g hg]
    have a1 := abs_le.mp (hf g hg)
    have a2 := abs_le.mp (hf' g hg)
    rw [abs_le]; constructor <;> linarith
  · rw [← ef, ← ef', sub_eq_add_neg, ← E_neg, ← E_add]
    refine E_congr fun g hg => ?_
    rw [one g hg]; push_cast; ring

/-- The factor of `wₖ` in the coordinate `j` of `w × e`. -/
def norR (e : ℕ → ℝ) (j k : ℕ) : ℝ :=
  match j, k with
  | 0, 1 => e 2
  | 0, 2 => -e 1
  | 1, 2 => e 0
  | 1, 0 => -e 2
  | 2, 0 => e 1
  | 2, 1 => -e 0
  | _, _ => 0

/-- The factor of `ωⱼ wₖ` in the inner product of `ω × x` and `w × e`. -/
def rotR (e x : ℕ → ℝ) (j k : ℕ) : ℝ := if j = k then e 0 * x 0 + e 1 * x 1 + e 2 * x 2 + -(e j * x k) else -(e j * x k)

/-- The factor of the coordinate `i` of the displacement times `wₖ`. -/
def disR (e : ℕ → ℝ) (c i k : ℕ) : ℝ :=
  match c, i with
  | 1, 0 => norR e 0 k
  | 1, 1 => norR e 1 k
  | 1, 2 => norR e 2 k
  | 2, 0 => -norR e 0 k
  | 2, 1 => -norR e 2 k
  | 2, 2 => -norR e 1 k
  | 4, 3 => norR e 0 k
  | 4, 4 => norR e 1 k
  | 4, 5 => norR e 2 k
  | 5, 3 => -norR e 0 k
  | 5, 4 => -norR e 2 k
  | 5, 5 => -norR e 1 k
  | _, _ => 0

/-- The edge from `a` to `b`. -/
noncomputable def ed (M : Mem) (t : Fin 3 → ℝ) (a b j : ℕ) : ℝ := X M t b j - X M t a j

/-- The factor of `wₖ` in the determinant of `e`, `e'` and `w`. -/
def areaR (e e' : ℕ → ℝ) (k : ℕ) : ℝ :=
  match k with
  | 0 => e 1 * e' 2 + -(e 2 * e' 1)
  | 1 => e 2 * e' 0 + -(e 0 * e' 2)
  | _ => e 0 * e' 1 + -(e 1 * e' 0)

section factors
variable (hM : small M = true)
include hM

theorem lin_small (v k : ℕ) : ∀ g ∈ grid, |zz ((Af.of (lf M (xn v k))).at g.1 g.2.1 g.2.2)| ≤ 2 ^ 27 := fun g hg => by
  simp only [small, Bool.and_eq_true, List.all_eq_true] at hM
  exact smallD_spec (hM.1 _ (lf_mem M (xn_lt v k)) g hg)

theorem mul_small (v k v' k' : ℕ) : ∀ g ∈ grid, |zz ((Af.of (lf M (xn v k))).mul (Af.of (lf M (xn v' k'))) g.1 g.2.1 g.2.2)| ≤ 2 ^ 54 := fun g hg => by
  simp only [small, Bool.and_eq_true, List.all_eq_true] at hM
  exact smallD_spec (hM.2 _ (lf_mem M (xn_lt v k)) _ (lf_mem M (xn_lt v' k')) g hg)

theorem rp_edge (a b j : ℕ) : Rp M t 1 (2 ^ 28) (X M t b j - X M t a j) fun T => T.edge a b j :=
  (rp_sub (by norm_num) (lin_small hM b j) (lin_small hM a j) (E_at t _) (E_at t _) fun G => by rw [Packs.edge, lin_eq, lin_eq]).mono le_rfl (by norm_num)

theorem rp_mul (v k v' k' u l u' l' : ℕ) : Rp M t 1 (2 ^ 55) (X M t v k * X M t v' k' - X M t u l * X M t u' l') fun T => ⟨T.mul v k v' k', T.mul u l u' l'⟩ :=
  (rp_sub le_rfl (mul_small hM v k v' k') (mul_small hM u l u' l') (E_prod t _ _) (E_prod t _ _) fun G => by rw [mul_eq, mul_eq]).mono le_rfl (by norm_num)

theorem rp_ex (c a b j k : ℕ) : Rp M t 1 (2 ^ 55) ((X M t b j - X M t a j) * X M t c k) fun T => T.ex c a b j k := by
  rw [sub_mul]; exact rp_mul hM b j c k a j c k

theorem rp_ee (a b c j k : ℕ) : Rp M t 2 (2 ^ 56) ((X M t b j - X M t a j) * (X M t c k - X M t a k)) fun T => T.ee a b c j k := by
  have := (rp_mul hM (t := t) b j c k b j a k).add (rp_mul hM (t := t) a j a k a j c k)
  have e : (X M t b j - X M t a j) * (X M t c k - X M t a k) = X M t b j * X M t c k - X M t b j * X M t a k + (X M t a j * X M t a k - X M t a j * X M t c k) := by ring
  rw [e]
  exact this.mono le_rfl (by norm_num)

theorem rp_nor (a b : ℕ) {j k : ℕ} (hj : j < 3) (hk : k < 3) : Rp M t 1 (2 ^ 28) (norR (ed M t a b) j k) fun T => T.nor a b j k := by
  have z : Rp M t 1 (2 ^ 28) 0 fun _ => .zero := .zero (by norm_num)
  have e := fun j => rp_edge hM (t := t) a b j
  interval_cases j <;> interval_cases k
  exacts [z, e 2, (e 1).neg, (e 2).neg, z, e 0, e 1, (e 0).neg, z]

theorem rp_dis (c a b : ℕ) {i k : ℕ} (hi : i < 6) (hk : k < 3) : Rp M t 1 (2 ^ 28) (disR (ed M t a b) c i k) fun T => T.dis c a b i k := by
  have z : Rp M t 1 (2 ^ 28) 0 fun _ => .zero := .zero (by norm_num)
  have h0 := rp_nor hM (t := t) a b (j := 0) (by norm_num) hk
  have h1 := rp_nor hM (t := t) a b (j := 1) (by norm_num) hk
  have h2 := rp_nor hM (t := t) a b (j := 2) (by norm_num) hk
  match c with
  | 0 => exact z
  | 1 => interval_cases i; exacts [h0, h1, h2, z, z, z]
  | 2 => interval_cases i; exacts [h0.neg, h2.neg, h1.neg, z, z, z]
  | 3 => exact z
  | 4 => interval_cases i; exacts [z, z, z, h0, h1, h2]
  | 5 => interval_cases i; exacts [z, z, z, h0.neg, h2.neg, h1.neg]
  | c + 6 => exact z

theorem rp_rot (c a b j k : ℕ) : Rp M t 4 (2 ^ 57) (rotR (ed M t a b) (X M t c) j k) fun T => T.rot c a b j k := by
  have h := rp_ex hM (t := t) c a b
  unfold rotR Packs.rot
  by_cases e : j = k
  · subst e
    rw [ite_eq_left rfl, Nat.beq_refl]
    exact ((((h 0 0).add (h 1 1)).add (h 2 2)).add (h j j).neg).mono le_rfl (by norm_num)
  · rw [ite_eq_right e, show j.beq k = false from beq_eq_false_iff_ne.mpr e]
    exact (h j k).neg.mono (by norm_num) (by norm_num)

theorem rp_area (a b c k : ℕ) : Rp M t 4 (2 ^ 57) (areaR (ed M t a b) (ed M t a c) k) fun T => T.area a b c k := by
  have h := rp_ee hM (t := t) a b c
  match k with
  | 0 => exact ((h 1 2).add (h 2 1).neg).mono le_rfl (by norm_num)
  | 1 => exact ((h 2 0).add (h 0 2).neg).mono le_rfl (by norm_num)
  | k + 2 => exact ((h 0 1).add (h 1 0).neg).mono le_rfl (by norm_num)

end factors

end NearSept.Kernel
