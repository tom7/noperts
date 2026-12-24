module

public import MathlibSubset
public import SeptopertFamilyKernel.Cut

/-!
# All inequalities of a leaf in one number

`ones L` has the digits 1 for each side and each of the 27 Bernstein coefficients. A column stands for three factors of the view; its value at a view has the
digits that belong to these factors, all with the same number added (`col_at`). In the test for a ray these added numbers cancel, because the seven digits of a ray
have a fixed sum. So the test says that every digit of the sum is at least 1 (`ray_spec`).
-/

@[expose] public section

namespace NearSept.Kernel

/-- The value of a difference. -/
def zz (D : Df) : ℤ := (D.p : ℤ) - D.m

theorem zz_add (u v : Df) : zz (u.add v) = zz u + zz v := by
  change ((u.p + v.p : ℕ) : ℤ) - ((u.m + v.m : ℕ) : ℤ) = _
  unfold zz; push_cast; ring

theorem zz_neg (u : Df) : zz u.neg = -zz u := by
  change (u.m : ℤ) - (u.p : ℤ) = _
  unfold zz; ring

theorem zz_zero : zz .zero = 0 := rfl

theorem zz_mul (u v : Df) : zz (u.mul v) = zz u * zz v := by
  change ((u.p * v.p + u.m * v.m : ℕ) : ℤ) - ((u.p * v.m + u.m * v.p : ℕ) : ℤ) = _
  unfold zz; push_cast; ring

theorem zz_ofInt (n : ℤ) : zz (.ofInt n) = n := by
  change ((n.toNat : ℕ) : ℤ) - (((-n).toNat : ℕ) : ℤ) = n
  omega

/-! ## The list of all inequalities -/

variable {α β : Type*}

/-- An inequality: a side, and the index of a Bernstein coefficient. -/
def idx : List Tr → List (Tr × (ℕ × ℕ × ℕ))
  | [] => []
  | t :: L => grid.map (fun g => (t, g)) ++ idx L

theorem mem_idx {t : Tr} {g : ℕ × ℕ × ℕ} (hg : g ∈ grid) : ∀ {L : List Tr}, t ∈ L → (t, g) ∈ idx L
  | [], h => absurd h List.not_mem_nil
  | s :: L, h => by
    rw [idx, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl (List.mem_map_of_mem hg)
    · exact .inr (mem_idx hg h)

theorem of_mem_idx {i : Tr × (ℕ × ℕ × ℕ)} : ∀ {L : List Tr}, i ∈ idx L → i.1 ∈ L ∧ i.2 ∈ grid
  | [], h => absurd h List.not_mem_nil
  | s :: L, h => by
    rw [idx, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_cons_self, hg⟩
    · exact ⟨List.mem_cons_of_mem _ (of_mem_idx h).1, (of_mem_idx h).2⟩

theorem pk_map {b : ℕ} (f : β → ℕ) (h : α → β) : ∀ L : List α, pk b f (L.map h) = pk b (fun a => f (h a)) L
  | [] => rfl
  | a :: L => by rw [List.map_cons, pk, pk, pk_map f h L]

theorem pz_map (f : β → ℤ) (h : α → β) : ∀ L : List α, pz f (L.map h) = pz (fun a => f (h a)) L
  | [] => rfl
  | a :: L => by rw [List.map_cons, pz, pz, pz_map f h L]

theorem pz_ones : ∀ L : List α, ((pk 112 (fun _ => 1) L : ℕ) : ℤ) = pz (fun _ => 1) L
  | [] => rfl
  | a :: L => by rw [pk, pz, ← pz_ones L]; push_cast; ring

set_option exponentiation.threshold 3100

/-- 27 digits 1. -/
def one27 : ℕ := pk 112 (fun _ => 1) grid

theorem one27_eq : (2 ^ 3024 - 1).div (2 ^ 112 - 1) = one27 := by decide +kernel

theorem ones_cons (t : Tr) (L : List Tr) : ones (t :: L) = ((ones L).mul (2 ^ 3024)).add one27 := by
  rw [← one27_eq]; rfl

theorem ones_eq : ∀ L : List Tr, ones L = pk 112 (fun _ => 1) (idx L)
  | [] => rfl
  | t :: L => by
    rw [ones_cons]
    rw [ones_eq L, idx, pk_append, pk_map, List.length_map]
    simp only [Nat.mul_eq, Nat.add_eq]
    rw [Nat.mul_comm, Nat.add_comm, one27, show 112 * grid.length = 3024 from rfl]

theorem gather_rep {f : Tr → Df} {φ : Tr × (ℕ × ℕ × ℕ) → ℤ} : ∀ {L : List Tr}, (∀ t ∈ L, zz (f t) = pz (fun g => φ (t, g)) grid) →
    zz (gather f L) = pz φ (idx L)
  | [], _ => rfl
  | t :: L, h => by
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.mp h
    have ih := gather_rep h2
    rw [idx, pz_append, pz_map, ← h1, ← ih, List.length_map]
    change (((gather f L).p * 2 ^ 3024 + (f t).p : ℕ) : ℤ) - (((gather f L).m * 2 ^ 3024 + (f t).m : ℕ) : ℤ) = _ + 2 ^ 3024 * _
    unfold zz
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    generalize (2 : ℤ) ^ 3024 = B
    ring

theorem gather_le {f : Tr → Df} {c : ℕ} : ∀ {L : List Tr}, (∀ t ∈ L, (f t).p ≤ c * one27 ∧ (f t).m ≤ c * one27) →
    (gather f L).p ≤ c * ones L ∧ (gather f L).m ≤ c * ones L
  | [], _ => ⟨Nat.zero_le _, Nat.zero_le _⟩
  | t :: L, h => by
    obtain ⟨⟨h1, h1'⟩, h2⟩ := List.forall_mem_cons.mp h
    obtain ⟨h3, h4⟩ := gather_le h2
    rw [ones_cons]
    simp only [gather, Nat.mul_eq, Nat.add_eq]
    generalize 2 ^ 3024 = B
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact ⟨Nat.add_le_add (Nat.mul_le_mul_right _ h3) h1, Nat.add_le_add (Nat.mul_le_mul_right _ h4) h1'⟩

/-! ## Columns -/

theorem sub_cast {p m o : ℕ} (hm : m ≤ 2 ^ 59 * o) : (((p.add (o.mul (2 ^ 59))).sub m : ℕ) : ℤ) = p - m + 2 ^ 59 * o := by
  change ((p + o * 2 ^ 59 - m : ℕ) : ℤ) = _
  omega

theorem col_at {o x y z : ℕ} {f : ℕ → Df} (h : ∀ k < 3, (f k).p ≤ 2 ^ 59 * o ∧ (f k).m ≤ 2 ^ 59 * o) :
    (((col o f).at x y z : ℕ) : ℤ) = zz (f 0) * ((x : ℤ) - 32768) + zz (f 1) * ((y : ℤ) - 32768) + zz (f 2) * ((z : ℤ) - 32768) +
      (((((x.add y).add z).add 163840).mul (2 ^ 59) : ℕ) : ℤ) * o := by
  obtain ⟨p0, m0⟩ := h 0 (by norm_num)
  obtain ⟨p1, m1⟩ := h 1 (by norm_num)
  obtain ⟨p2, m2⟩ := h 2 (by norm_num)
  have e0 := sub_cast (p := (f 0).p) m0
  have e1 := sub_cast (p := (f 1).p) m1
  have e2 := sub_cast (p := (f 2).p) m2
  unfold col
  generalize ((f 0).p.add (o.mul (2 ^ 59))).sub (f 0).m = a0 at *
  generalize ((f 1).p.add (o.mul (2 ^ 59))).sub (f 1).m = a1 at *
  generalize ((f 2).p.add (o.mul (2 ^ 59))).sub (f 2).m = a2 at *
  change ((a0 * x + a1 * y + a2 * z + (o * 2 ^ 77 - (a0 + a1 + a2) * 32768) : ℕ) : ℤ) = _ + (((x + y + z + 163840) * 2 ^ 59 : ℕ) : ℤ) * o
  have hc : ((o * 2 ^ 77 - (a0 + a1 + a2) * 32768 : ℕ) : ℤ) = o * 2 ^ 77 - (a0 + a1 + a2) * 32768 := by omega
  rw [Nat.cast_add, hc]
  unfold zz
  push_cast
  linear_combination ((x : ℤ) - 32768) * e0 + ((y : ℤ) - 32768) * e1 + ((z : ℤ) - 32768) * e2

/-! ## The test for one ray -/

theorem pz_comb (I : List α) (a b c d e f p q r s t u : α → ℤ) (c0 c1 c2 c3 c4 c5 p0 p1 p2 t0 t1 t2 : ℤ) :
    pz (fun i => c0 * a i + c1 * b i + c2 * c i + c3 * d i + c4 * e i + c5 * f i + (p0 * p i + p1 * q i + p2 * r i) + (t0 * s i + t1 * t i + t2 * u i) - 1) I =
      c0 * pz a I + c1 * pz b I + c2 * pz c I + c3 * pz d I + c4 * pz e I + c5 * pz f I + (p0 * pz p I + p1 * pz q I + p2 * pz r I) +
        (t0 * pz s I + t1 * pz t I + t2 * pz u I) - pz (fun _ => 1) I := by
  induction I with
  | nil => simp [pz]
  | cons i I ih => simp only [pz]; rw [ih]; ring

theorem nonneg_spec {I : List α} {o P N : ℕ} {F : α → ℤ} (ho : o = pk 112 (fun _ => 1) I) (h : nonneg (o.mul (2 ^ 111)) P N = true)
    (hF : ∀ i ∈ I, |F i| < 2 ^ 111) (e : (P : ℤ) - N = pz F I) : ∀ i ∈ I, 0 ≤ F i := by
  unfold nonneg at h
  rw [Bool.and_eq_true] at h
  have h1 : N ≤ P := Nat.le_of_ble_eq_true h.1
  have h2 : (P - N) &&& (o * 2 ^ 111) = 0 := Nat.eq_of_beq_eq_true h.2
  refine pz_nonneg (V := P - N) hF (by rw [Nat.cast_sub h1, e]) ?_
  rw [← ho, Nat.mul_comm]; exact h2

theorem sum6_le {c0 c1 c2 c3 c4 c5 x0 x1 x2 x3 x4 x5 B : ℤ} (h0 : |x0| ≤ B) (h1 : |x1| ≤ B) (h2 : |x2| ≤ B) (h3 : |x3| ≤ B) (h4 : |x4| ≤ B)
    (h5 : |x5| ≤ B) : |c0 * x0 + c1 * x1 + c2 * x2 + c3 * x3 + c4 * x4 + c5 * x5| ≤ (|c0| + |c1| + |c2| + |c3| + |c4| + |c5|) * B := by
  have m : ∀ c x : ℤ, |x| ≤ B → |c * x| ≤ |c| * B := fun c x h => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have := m c0 x0 h0; have := m c1 x1 h1; have := m c2 x2 h2; have := m c3 x3 h3; have := m c4 x4 h4; have := m c5 x5 h5
  rw [abs_le] at *
  constructor <;> linarith

theorem sum3_le {c0 c1 c2 x0 x1 x2 b B : ℤ} (g0 : |c0| ≤ b) (g1 : |c1| ≤ b) (g2 : |c2| ≤ b) (h0 : |x0| ≤ B) (h1 : |x1| ≤ B) (h2 : |x2| ≤ B) :
    |c0 * x0 + c1 * x1 + c2 * x2| ≤ 3 * (b * B) := by
  have hb : 0 ≤ b := (abs_nonneg _).trans g0
  have m : ∀ c x : ℤ, |c| ≤ b → |x| ≤ B → |c * x| ≤ b * B := fun c x h h' => by rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) hb
  have := m c0 x0 g0 h0; have := m c1 x1 g1 h1; have := m c2 x2 g2 h2
  rw [abs_le] at *
  constructor <;> linarith

theorem scale_le {k n c : ℕ} {X B : ℤ} (hB : 0 ≤ B) (hk : k * n ≤ 2 ^ c) (h : |X| ≤ B * n) : |(k : ℤ) * X| ≤ B * 2 ^ c := by
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg k)]
  calc _ ≤ (k : ℤ) * (B * n) := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg k)
    _ = B * (k * n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hB

theorem small_sum {x y z : ℤ} (h1 : |x| ≤ 3 * 2 ^ 43 * 2 ^ 60) (h2 : |y| ≤ 3 * (3 * 2 ^ 72) * 2 ^ 33) (h3 : |z| ≤ 3 * (3 * 2 ^ 43) * 2 ^ 60) :
    |x + y + z - 1| < 2 ^ 111 := by
  rw [abs_le] at h1 h2 h3
  rw [abs_lt]
  constructor <;> linarith

/-- The test for one ray: the claimed value is at least 1 for each inequality. -/
theorem ray_spec {I : List α} {o l A B C D E F P Q R S T U : ℕ} {a b c d e f p q r s t u : α → ℤ} (ho : o = pk 112 (fun _ => 1) I)
    (hA : (A : ℤ) = pz a I + l * o) (hB : (B : ℤ) = pz b I + l * o) (hC : (C : ℤ) = pz c I + l * o) (hD : (D : ℤ) = pz d I + l * o)
    (hE : (E : ℤ) = pz e I + l * o) (hF : (F : ℤ) = pz f I + l * o) (hP : (P : ℤ) = pz p I + l * o) (hQ : (Q : ℤ) = pz q I + l * o)
    (hR : (R : ℤ) = pz r I + l * o) (hS : (S : ℤ) = pz s I + l * o) (hT : (T : ℤ) = pz t I + l * o) (hU : (U : ℤ) = pz u I + l * o)
    (bd : ∀ i ∈ I, (|a i| ≤ 3 * 2 ^ 43 ∧ |b i| ≤ 3 * 2 ^ 43 ∧ |c i| ≤ 3 * 2 ^ 43 ∧ |d i| ≤ 3 * 2 ^ 43 ∧ |e i| ≤ 3 * 2 ^ 43 ∧ |f i| ≤ 3 * 2 ^ 43) ∧
      (|p i| ≤ 3 * 2 ^ 72 ∧ |q i| ≤ 3 * 2 ^ 72 ∧ |r i| ≤ 3 * 2 ^ 72) ∧ |s i| ≤ 3 * 2 ^ 43 ∧ |t i| ≤ 3 * 2 ^ 43 ∧ |u i| ≤ 3 * 2 ^ 43)
    {y : Ra} (h0 : crd y 0 + crd y 1 + crd y 2 + crd y 3 + crd y 4 + crd y 5 + crd y 6 = 0)
    (hs : |crd y 0| + |crd y 1| + |crd y 2| + |crd y 3| + |crd y 4| + |crd y 5| ≤ y.s)
    {k m g n p0 p1 p2 t0 t1 t2 : ℕ} (l0 : p0 < 2 * n) (l1 : p1 < 2 * n) (l2 : p2 < 2 * n) (l3 : t0 < 2 * n) (l4 : t1 < 2 * n) (l5 : t2 < 2 * n)
    (h : ray (view o (o.mul (2 ^ 111)) l A B C D E F P Q R S T U) y k m g n p0 p1 p2 t0 t1 t2 = true) : ∀ i ∈ I,
    1 ≤ (k : ℤ) * (crd y 0 * a i + crd y 1 * b i + crd y 2 * c i + crd y 3 * d i + crd y 4 * e i + crd y 5 * f i) +
      m * (((p0 : ℤ) - n) * p i + ((p1 : ℤ) - n) * q i + ((p2 : ℤ) - n) * r i) + g * (((t0 : ℤ) - n) * s i + ((t1 : ℤ) - n) * t i + ((t2 : ℤ) - n) * u i) := by
  unfold ray view at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, h⟩ := h
  have g1' : k * y.s ≤ 2 ^ 60 := Nat.le_of_ble_eq_true g1
  have g2' : m * n ≤ 2 ^ 33 := Nat.le_of_ble_eq_true g2
  have g3' : g * n ≤ 2 ^ 60 := Nat.le_of_ble_eq_true g3
  let G : α → ℤ := fun i => (k * crd y 0) * a i + (k * crd y 1) * b i + (k * crd y 2) * c i + (k * crd y 3) * d i + (k * crd y 4) * e i + (k * crd y 5) * f i +
    ((m * ((p0 : ℤ) - n)) * p i + (m * ((p1 : ℤ) - n)) * q i + (m * ((p2 : ℤ) - n)) * r i) +
    ((g * ((t0 : ℤ) - n)) * s i + (g * ((t1 : ℤ) - n)) * t i + (g * ((t2 : ℤ) - n)) * u i) - 1
  have key := nonneg_spec (F := G) ho h (fun i hi => ?_) ?_
  · intro i hi
    have := key i hi
    simp only [G] at this
    linarith
  · obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩ := bd i hi
    have pn : ∀ x : ℕ, x < 2 * n → |(x : ℤ) - n| ≤ n := fun x hx => by rw [abs_le]; constructor <;> omega
    have s1 := sum6_le (c0 := crd y 0) (c1 := crd y 1) (c2 := crd y 2) (c3 := crd y 3) (c4 := crd y 4) (c5 := crd y 5) a1 a2 a3 a4 a5 a6
    have s2 := sum3_le (pn _ l0) (pn _ l1) (pn _ l2) b1 b2 b3
    have s3 := sum3_le (pn _ l3) (pn _ l4) (pn _ l5) c1 c2 c3
    replace s1 := s1.trans (mul_le_mul_of_nonneg_right hs (by norm_num))
    have r1 := scale_le (by norm_num) g1' (s1.trans_eq (mul_comm _ _))
    have r2 := scale_le (by norm_num) g2' (s2.trans_eq (by ring : _ = (3 * (3 * 2 ^ 72) : ℤ) * n))
    have r3 := scale_le (by norm_num) g3' (s3.trans_eq (by ring : _ = (3 * (3 * 2 ^ 43) : ℤ) * n))
    have e : G i = (k : ℤ) * (crd y 0 * a i + crd y 1 * b i + crd y 2 * c i + crd y 3 * d i + crd y 4 * e i + crd y 5 * f i) +
      m * (((p0 : ℤ) - n) * p i + ((p1 : ℤ) - n) * q i + ((p2 : ℤ) - n) * r i) +
      g * (((t0 : ℤ) - n) * s i + ((t1 : ℤ) - n) * t i + ((t2 : ℤ) - n) * u i) - 1 := by simp only [G]; ring
    rw [e]
    exact small_sum r1 r2 r3
  · have cr : ∀ i, (dg y.p i : ℤ) = crd y i + 2 ^ 60 := fun i => by rw [crd]; ring
    rw [pz_comb, ← pz_ones, ← ho]
    simp only [Nat.add_eq, Nat.mul_eq]
    push_cast
    simp only [cr, hA, hB, hC, hD, hE, hF, hP, hQ, hR, hS, hT, hU]
    clear bd h ho hA hB hC hD hE hF hP hQ hR hS hT hU cr hs
    generalize pz a I = a at *; generalize pz b I = b at *; generalize pz c I = c at *; generalize pz d I = d at *
    generalize pz e I = e at *; generalize pz f I = f at *; generalize pz p I = p at *; generalize pz q I = q at *
    generalize pz r I = r at *; generalize pz s I = s at *; generalize pz t I = t at *; generalize pz u I = u at *
    linear_combination (k : ℤ) * l * o * h0

/-- Every ray has a motion that passes the test. -/
theorem rays_spec {V : Vw} : ∀ {R : List Ra} {D : ℕ}, Kernel.rays V R D = true → ∀ y ∈ R, ∃ k m g n p0 p1 p2 t0 t1 t2 : ℕ, 0 < k ∧
    p0 < 2 * n ∧ p1 < 2 * n ∧ p2 < 2 * n ∧ t0 < 2 * n ∧ t1 < 2 * n ∧ t2 < 2 * n ∧ ray V y k m g n p0 p1 p2 t0 t1 t2 = true
  | [], _, _ => fun _ h => absurd h List.not_mem_nil
  | r :: R, D, h => by
    rw [Kernel.rays] at h
    simp only [fN_eq, Bool.and_eq_true] at h
    have lt : ∀ E b i, bt E (Nat.add b 1) i < 2 * Nat.pow 2 b := fun E b i => by
      have : bt E (b + 1) i < 2 ^ (b + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
      rw [pow_succ'] at this
      exact this
    exact List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, _, _, _, _, Nat.two_pow_pos _, lt _ _ _, lt _ _ _, lt _ _ _, lt _ _ _, lt _ _ _, lt _ _ _, h.1⟩,
      rays_spec h.2⟩

end NearSept.Kernel
