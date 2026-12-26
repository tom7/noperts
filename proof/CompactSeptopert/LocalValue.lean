module

public import CompactSeptopert.LocalRep
public import CompactSeptopert.Leaf

@[expose] public section

/-!
# The formulas of the checker

The large integers `val`, `gc` and `tri` of the checker stand for the real numbers `psumR`, `gR` and `n · (c × w)`.
-/

set_option linter.concreteInstances false

namespace CompactSeptopert.Local

open scoped Matrix

variable [Solid]

/-- The vertices. -/
def vN (j : ℕ) : Fin 3 → ℝ := ![vx j, vy j, vz j]

theorem vx_le (j : ℕ) : (vx j).natAbs ≤ Solid.m := by
  obtain ⟨⟨ha, hb, hc, hd, he⟩, -⟩ := Solid.size
  unfold vx; split <;> assumption
theorem vy_le (j : ℕ) : (vy j).natAbs ≤ Solid.m := by
  obtain ⟨⟨ha, hb, hc, hd, he⟩, -⟩ := Solid.size
  unfold vy; split <;> assumption
theorem vz_le (j : ℕ) : (vz j).natAbs ≤ Solid.m := by
  obtain ⟨⟨ha, hb, hc, hd, he⟩, -⟩ := Solid.size
  unfold vz; split <;> assumption

/-- The number of the vertex. -/
def ix (j : ℕ) : Fin 7 := if h : j < 7 then ⟨j, h⟩ else 6

theorem vN_eq (j : ℕ) : vN j = vR (ix j) := by
  by_cases h : j < 7
  · interval_cases j <;> funext k <;> fin_cases k <;> norm_num [vN, vR, ix, V, vx, vy, vz]
  · have h1 : vx j = Solid.e := by unfold vx; split <;> first | rfl | omega
    have h2 : vy j = Solid.e := by unfold vy; split <;> first | rfl | omega
    have h3 : vz j = Solid.e := by unfold vz; split <;> first | rfl | omega
    unfold vN ix; rw [dite_eq_right h, h1, h2, h3]
    funext k; fin_cases k <;> norm_num [vR, V]

/-- The vector of a contact. -/
def Contact.c (t : Contact) : Fin 3 → ℝ := ![t.c0, t.c1, t.c2]

/-- `c · ((N v_i - D v_j) × n)`. -/
def cvR (n : Fin 3 → ℝ) (q : ℝ) (u : Fin 3 → ℝ) (t : Contact) : ℝ :=
  t.c ⬝ᵥ ((turn q u (vN t.i) - qsq q u • vN t.j) ⨯₃ n)

def csumR (f : Contact → ℝ) : List Contact → ℝ
  | [] => 0
  | t :: l => f t + csumR f l

/-- `∑ s ^ e ∑ f`. -/
def psumR (f : Contact → ℝ) (s : ℝ) : ℕ → List (List Contact) → ℝ
  | _, [] => 0
  | e, l :: L => s ^ e * csumR f l + psumR f s (e + 1) L

variable {K : Ctx} {d d' : Deg} {c c' : ℕ}

omit [Solid] in
theorem Rep.crs {a1 a2 b1 b2 : ℤ} {A1 A2 B1 B2 : ℝ} (h1 : Rep K d c a1 A1) (h2 : Rep K d c a2 A2) (h3 : Rep K d' c' b1 B1) (h4 : Rep K d' c' b2 B2) :
    Rep K (d.add d') (2 * (c * c')) (crs a1 a2 b1 b2) (A1 * B2 - A2 * B1) :=
  ((h1.mul h4).sub (h2.mul h3)).mono (by omega)

omit [Solid] in
theorem Rep.crsc {a1 a2 b1 b2 : ℤ} {M : ℕ} {B1 B2 : ℝ} (h1 : a1.natAbs ≤ M) (h2 : a2.natAbs ≤ M) (h3 : Rep K d c b1 B1) (h4 : Rep K d c b2 B2) :
    Rep K d (2 * (M * c)) (Local.crs a1 a2 b1 b2) (a1 * B2 - a2 * B1) :=
  ((h4.smul' h1).sub (h3.smul' h2)).mono (by omega)

omit [Solid] in
theorem Rep.dotc {a0 a1 a2 b0 b1 b2 : ℤ} {M : ℕ} {B0 B1 B2 : ℝ} (h0 : a0.natAbs ≤ M) (h1 : a1.natAbs ≤ M) (h2 : a2.natAbs ≤ M)
    (h3 : Rep K d c b0 B0) (h4 : Rep K d c b1 B1) (h5 : Rep K d c b2 B2) :
    Rep K d (3 * (M * c)) (Local.dot a0 a1 a2 b0 b1 b2) (a0 * B0 + a1 * B1 + a2 * B2) :=
  (((h3.smul' h0).add (h4.smul' h1)).add (h5.smul' h2)).mono (by omega)

omit [Solid] in
theorem Deg.add_comm (d e : Deg) : d.add e = e.add d := Deg.ext' fun i => by simp only [Deg.at_add]; omega

/-- The numbers in the leaf are at most `2 ^ cb`. -/
def Contact.Small (cb : ℕ) (t : Contact) : Prop := t.c0.natAbs ≤ 2 ^ cb ∧ t.c1.natAbs ≤ 2 ^ cb ∧ t.c2.natAbs ≤ 2 ^ cb

section
variable {n0 n1 n2 Q u0 u1 u2 : ℤ} {n u : Fin 3 → ℝ} {q : ℝ} {dn du : Deg} {N qn U : ℕ}

omit [Solid] in
theorem Rep.csum {f : Contact → ℤ} {fR : Contact → ℝ} : ∀ {l : List Contact}, (∀ t ∈ l, Rep K d c (f t) (fR t)) →
    Rep K d (l.length * c) (csum f l) (csumR fR l)
  | [], _ => by rw [List.length_nil, zero_mul]; exact Rep.zero
  | t :: l, h => ((h t List.mem_cons_self).add (Rep.csum fun t' ht => h t' (List.mem_cons_of_mem _ ht))).mono (by rw [List.length_cons]; ring_nf; rfl)

omit [Solid] in
theorem Rep.psum {f : Contact → ℤ} {fR : Contact → ℝ} {S : ℕ → ℤ} {s : ℝ} {E : ℕ} (hS : ∀ e ≤ E, Rep K d' 1 (S e) (s ^ e)) :
    ∀ {L : List (List Contact)} {e : ℕ}, e + L.length ≤ E + 1 → (∀ l ∈ L, l.length ≤ 64) → (∀ l ∈ L, ∀ t ∈ l, Rep K d c (f t) (fR t)) →
      Rep K (d.add d') (L.length * (64 * c)) (psum f S e L) (psumR fR s e L)
  | [], _, _, _, _ => by rw [List.length_nil, zero_mul]; exact Rep.zero
  | l :: L, e, hE, hl, h => by
    rw [List.length_cons] at hE
    have h1 := (hS e (by omega)).mul (Rep.csum (h l List.mem_cons_self))
    rw [Deg.add_comm] at h1
    refine (h1.add (Rep.psum hS (L := L) (e := e + 1) (by omega) (fun l' h' => hl l' (List.mem_cons_of_mem _ h'))
      fun l' h' => h l' (List.mem_cons_of_mem _ h'))).mono ?_
    rw [List.length_cons, one_mul, add_mul, one_mul, _root_.add_comm]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (hl l List.mem_cons_self)) _

/-- The left side of the inequality. -/
theorem Rep.val (h0 : Rep K dn N n0 (n 0)) (h1 : Rep K dn N n1 (n 1)) (h2 : Rep K dn N n2 (n 2)) (hQ : Rep K du qn Q q)
    (k0 : Rep K du U u0 (u 0)) (k1 : Rep K du U u1 (u 1)) (k2 : Rep K du U u2 (u 2)) {S : ℕ → ℤ} {s : ℝ} {E cb : ℕ}
    (hS : ∀ e ≤ E, Rep K d' 1 (S e) (s ^ e)) {L : List (List Contact)} (hE : L.length ≤ E + 1) (hl : ∀ l ∈ L, l.length ≤ 64)
    (hc : ∀ l ∈ L, ∀ t ∈ l, t.Small cb) :
    Rep K (((du.add du).add dn).add d') ((qn + U) * (qn + U) * (6144 * Solid.m * (E + 1) * N) * 2 ^ cb) (val n0 n1 n2 Q u0 u1 u2 S L)
      (psumR (cvR n q u) s 0 L) := by
  set A := (qn + U) * (qn + U) with hA
  have b1 : qn * qn ≤ A := Nat.mul_le_mul (by omega) (by omega)
  have b2 : U * U ≤ A := Nat.mul_le_mul (by omega) (by omega)
  have b3 : qn * U ≤ A := Nat.mul_le_mul (by omega) (by omega)
  have qq := (hQ.mul hQ).mono b1
  have u00 := (k0.mul k0).mono b2
  have u11 := (k1.mul k1).mono b2
  have u22 := (k2.mul k2).mono b2
  have u01 := (k0.mul k1).mono b2
  have u02 := (k0.mul k2).mono b2
  have u12 := (k1.mul k2).mono b2
  have q0 := (hQ.mul k0).mono b3
  have q1 := (hQ.mul k1).mono b3
  have q2 := (hQ.mul k2).mono b3
  have two : (2 : ℤ).natAbs ≤ 2 := le_rfl
  have N00 := ((qq.add u00).sub (u11.add u22)).mono (c' := 4 * A) (by omega)
  have N10 := ((u01.add q2).smul' two).mono (c' := 4 * A) (by omega)
  have N20 := ((u02.sub q1).smul' two).mono (c' := 4 * A) (by omega)
  have N01 := ((u01.sub q2).smul' two).mono (c' := 4 * A) (by omega)
  have N11 := ((qq.add u11).sub (u00.add u22)).mono (c' := 4 * A) (by omega)
  have N21 := ((u12.add q0).smul' two).mono (c' := 4 * A) (by omega)
  have N02 := ((u02.add q1).smul' two).mono (c' := 4 * A) (by omega)
  have N12 := ((u12.sub q0).smul' two).mono (c' := 4 * A) (by omega)
  have N22 := ((qq.add u22).sub (u00.add u11)).mono (c' := 4 * A) (by omega)
  have D := ((qq.add u00).add (u11.add u22)).mono (c' := 4 * A) (by omega)
  have m0 := D.mul h0
  have m1 := D.mul h1
  have m2 := D.mul h2
  have key := Rep.psum (K := K) (d := (du.add du).add dn) (d' := d') (c := 96 * Solid.m * (A * N) * 2 ^ cb) (fR := cvR n q u)
    (f := cval (Local.crs _ _ n1 n2) (Local.crs _ _ n2 n0) (Local.crs _ _ n0 n1) (Local.crs _ _ n1 n2) (Local.crs _ _ n2 n0) (Local.crs _ _ n0 n1)
      (Local.crs _ _ n1 n2) (Local.crs _ _ n2 n0) (Local.crs _ _ n0 n1) _ _ _) hS (L := L) (e := 0) (by omega) hl fun l hl' t ht => by
    obtain ⟨c0, c1, c2⟩ := hc l hl' t ht
    have s0 := ((Rep.dotc (vx_le t.i) (vy_le t.i) (vz_le t.i) (N10.crs N20 h1 h2) (N11.crs N21 h1 h2) (N12.crs N22 h1 h2)).sub
      (Rep.crsc (vy_le t.j) (vz_le t.j) m1 m2)).mono (c' := 32 * Solid.m * (A * N)) (by apply le_of_eq; ring)
    have s1 := ((Rep.dotc (vx_le t.i) (vy_le t.i) (vz_le t.i) (N20.crs N00 h2 h0) (N21.crs N01 h2 h0) (N22.crs N02 h2 h0)).sub
      (Rep.crsc (vz_le t.j) (vx_le t.j) m2 m0)).mono (c' := 32 * Solid.m * (A * N)) (by apply le_of_eq; ring)
    have s2 := ((Rep.dotc (vx_le t.i) (vy_le t.i) (vz_le t.i) (N00.crs N10 h0 h1) (N01.crs N11 h0 h1) (N02.crs N12 h0 h1)).sub
      (Rep.crsc (vx_le t.j) (vy_le t.j) m0 m1)).mono (c' := 32 * Solid.m * (A * N)) (by apply le_of_eq; ring)
    refine ((Rep.dotc c0 c1 c2 s0 s1 s2).mono (c' := 96 * Solid.m * (A * N) * 2 ^ cb) (by apply le_of_eq; ring)).of_eq ?_
    simp [cvR, Contact.c, vN, turn, qsq, dotProduct, Fin.sum_univ_three, crossProduct, Matrix.vecHead, Matrix.vecTail]
    ring
  refine Rep.mono key ?_
  calc L.length * (64 * (96 * Solid.m * (A * N) * 2 ^ cb)) ≤ (E + 1) * (64 * (96 * Solid.m * (A * N) * 2 ^ cb)) := Nat.mul_le_mul_right _ hE
    _ = _ := by ring

/-- `2 q² |n|² - (q (n·m) + u·(m × n))²` for `m = (1, 0, -1)`. -/
def gR (n : Fin 3 → ℝ) (q : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  2 * q ^ 2 * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) - (q * (n 0 - n 2) + (u 0 * n 1 - u 1 * (n 0 + n 2) + u 2 * n 1)) ^ 2

omit [Solid] in
theorem Rep.gc (h0 : Rep K dn N n0 (n 0)) (h1 : Rep K dn N n1 (n 1)) (h2 : Rep K dn N n2 (n 2)) (hQ : Rep K du qn Q q)
    (k0 : Rep K du U u0 (u 0)) (k1 : Rep K du U u1 (u 1)) (k2 : Rep K du U u2 (u 2)) :
    Rep K ((du.add dn).add (du.add dn)) ((qn + U) * (qn + U) * (16 * (N * N))) (gc n0 n1 n2 Q u0 u1 u2) (gR n q u) := by
  have a := hQ.mul h1
  have b := hQ.mul (h0.add h2)
  have c := hQ.mul (h0.sub h2)
  have z1 := h1.mul (k0.add k2)
  have z2 := k1.mul (h0.add h2)
  rw [Deg.add_comm] at z1
  have z := (z1.sub z2).mono (c' := 4 * (U * N)) (by apply le_of_eq; ring)
  have two : (2 : ℤ).natAbs ≤ 2 := le_rfl
  refine ((((a.mul a).smul' two).add (b.mul b)).sub (z.mul ((c.smul' two).add z))).mono ?_ |>.of_eq ?_
  · have : (qn + U) * (qn + U) * (16 * (N * N)) = 2 * (qn * N * (qn * N)) + qn * (N + N) * (qn * (N + N)) +
        4 * (U * N) * (2 * (qn * (N + N)) + 4 * (U * N)) + (10 * (qn * qn * (N * N)) + 16 * (qn * U * (N * N))) := by ring
    omega
  · unfold gR; push_cast; ring

end

/-! ### The supports -/

/-- `n · (c × w)` for `w = v_j - v_k`. -/
def triZ (n0 n1 n2 : ℤ) (t : Contact) (k : ℕ) : ℤ :=
  tri n0 n1 n2 t.c0 t.c1 t.c2 (Int.sub (vx t.j) (vx k)) (Int.sub (vy t.j) (vy k)) (Int.sub (vz t.j) (vz k))

theorem tri_eq (n0 n1 n2 z : ℤ) (t : Contact) : tri n0 n1 n2 t.c0 t.c1 t.c2 (dif vx z t.j) (dif vy z t.j) (dif vz z t.j) =
    ∑ k ∈ Finset.range 7, z ^ k * triZ n0 n1 n2 t k := by
  have ha : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  have hs : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, triZ, tri, dif, sumz, dot, crs, ha, hm, hs]
  generalize vx t.j = a; generalize vy t.j = b; generalize vz t.j = c
  generalize vx 0 = a0; generalize vx 1 = a1; generalize vx 2 = a2; generalize vx 3 = a3; generalize vx 4 = a4; generalize vx 5 = a5; generalize vx 6 = a6
  generalize vy 0 = b0; generalize vy 1 = b1; generalize vy 2 = b2; generalize vy 3 = b3; generalize vy 4 = b4; generalize vy 5 = b5; generalize vy 6 = b6
  generalize vz 0 = c0; generalize vz 1 = c1; generalize vz 2 = c2; generalize vz 3 = c3; generalize vz 4 = c4; generalize vz 5 = c5; generalize vz 6 = c6
  ring

theorem Rep.triZ {n0 n1 n2 : ℤ} {n : Fin 3 → ℝ} {N cb : ℕ} (h0 : Rep K d N n0 (n 0)) (h1 : Rep K d N n1 (n 1)) (h2 : Rep K d N n2 (n 2)) {t : Contact}
    (ht : t.Small cb) (k : ℕ) : Rep K d (12 * Solid.m * N * 2 ^ cb) (triZ n0 n1 n2 t k) ((n ⨯₃ t.c) ⬝ᵥ (vN t.j - vN k)) := by
  obtain ⟨c0, c1, c2⟩ := ht
  have sm : ∀ {a b : ℤ}, a.natAbs ≤ Solid.m → b.natAbs ≤ Solid.m → (Int.sub a b).natAbs ≤ 2 * Solid.m := fun {a b} h h' => by
    show (a - b).natAbs ≤ 2 * Solid.m; omega
  have x := sm (vx_le t.j) (vx_le k)
  have y := sm (vy_le t.j) (vy_le k)
  have z := sm (vz_le t.j) (vz_le k)
  have cr : ∀ {a b a' b' : ℤ}, a.natAbs ≤ 2 ^ cb → b.natAbs ≤ 2 ^ cb → a'.natAbs ≤ 2 * Solid.m → b'.natAbs ≤ 2 * Solid.m → (Local.crs a b a' b').natAbs ≤ 4 * Solid.m * 2 ^ cb := by
    intro a b a' b' h h' h'' h'''
    have e1 := Nat.mul_le_mul h h'''
    have e2 := Nat.mul_le_mul h' h''
    rw [← Int.natAbs_mul] at e1 e2
    have e3 : 2 ^ cb * (2 * Solid.m) + 2 ^ cb * (2 * Solid.m) = 4 * Solid.m * 2 ^ cb := by ring
    show (a * b' - b * a').natAbs ≤ _
    omega
  have e := ((h0.smul' (cr c1 c2 y z)).add (h1.smul' (cr c2 c0 z x))).add (h2.smul' (cr c0 c1 x y))
  have comm : ∀ a b : ℤ, Int.mul a b = Int.mul b a := Int.mul_comm
  unfold Local.triZ tri dot
  rw [comm n0, comm n1, comm n2]
  refine (e.mono (by apply le_of_eq; ring)).of_eq ?_
  have hs : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
  simp [Local.crs, hs, Contact.c, vN, dotProduct, Fin.sum_univ_three, crossProduct]
  ring

end CompactSeptopert.Local

end
