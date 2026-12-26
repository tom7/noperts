module

public import Compact.LocalCheck
public import Compact.PolyRep
public import Compact.Gap
public import Compact.Symmetry

@[expose] public section

/-!
# The formulas of the checker

The large integers `val`, `gc` and `tri` of the checker stand for the real numbers `psumR`, `gR` and `n · (c × w)`.
-/

namespace Compact.Local

open scoped Matrix

section
variable (P : Solid)

/-- The vertex `j`, or the last one. -/
def vN (j : ℕ) : Fin 3 → ℝ := vec (pick P.pts j)

theorem vx_le (j : ℕ) : (vx P j).natAbs ≤ P.m := (P.size _ (pick_mem j P.pts_ne)).1
theorem vy_le (j : ℕ) : (vy P j).natAbs ≤ P.m := (P.size _ (pick_mem j P.pts_ne)).2.1
theorem vz_le (j : ℕ) : (vz P j).natAbs ≤ P.m := (P.size _ (pick_mem j P.pts_ne)).2.2

theorem exists_vN (j : ℕ) : ∃ k, P.vert k = vN P j := P.mem_vert (pick_mem j P.pts_ne)

end

variable {P : Solid}

/-- The vector of a contact. -/
def Contact.c (t : Contact) : Fin 3 → ℝ := ![t.c0, t.c1, t.c2]

/-- `c · ((N v_i - D v_j) × n)`. -/
def cvR (P : Solid) (n : Fin 3 → ℝ) (q : ℝ) (u : Fin 3 → ℝ) (t : Contact) : ℝ :=
  t.c ⬝ᵥ ((turn q u (vN P t.i) - qsq q u • vN P t.j) ⨯₃ n)

/-- The sum over a list of contacts. -/
def csumR (f : Contact → ℝ) : List Contact → ℝ
  | [] => 0
  | t :: l => f t + csumR f l

/-- `∑ s ^ e ∑ f`. -/
def psumR (f : Contact → ℝ) (s : ℝ) : ℕ → List (List Contact) → ℝ
  | _, [] => 0
  | e, l :: L => s ^ e * csumR f l + psumR f s (e + 1) L

variable {K : Ctx} {d d' : Deg} {c c' : ℕ}

theorem Rep.crs {a1 a2 b1 b2 : ℤ} {A1 A2 B1 B2 : ℝ} (h1 : Rep K d c a1 A1) (h2 : Rep K d c a2 A2) (h3 : Rep K d' c' b1 B1) (h4 : Rep K d' c' b2 B2) :
    Rep K (d.add d') (2 * (c * c')) (crs a1 a2 b1 b2) (A1 * B2 - A2 * B1) :=
  ((h1.mul h4).sub (h2.mul h3)).mono (by omega)

theorem Rep.crsc {a1 a2 b1 b2 : ℤ} {M : ℕ} {B1 B2 : ℝ} (h1 : a1.natAbs ≤ M) (h2 : a2.natAbs ≤ M) (h3 : Rep K d c b1 B1) (h4 : Rep K d c b2 B2) :
    Rep K d (2 * (M * c)) (Local.crs a1 a2 b1 b2) (a1 * B2 - a2 * B1) :=
  ((h4.smul' h1).sub (h3.smul' h2)).mono (by omega)

theorem Rep.dotc {a0 a1 a2 b0 b1 b2 : ℤ} {M : ℕ} {B0 B1 B2 : ℝ} (h0 : a0.natAbs ≤ M) (h1 : a1.natAbs ≤ M) (h2 : a2.natAbs ≤ M)
    (h3 : Rep K d c b0 B0) (h4 : Rep K d c b1 B1) (h5 : Rep K d c b2 B2) :
    Rep K d (3 * (M * c)) (Local.dot a0 a1 a2 b0 b1 b2) (a0 * B0 + a1 * B1 + a2 * B2) :=
  (((h3.smul' h0).add (h4.smul' h1)).add (h5.smul' h2)).mono (by omega)

theorem Deg.add_comm (d e : Deg) : d.add e = e.add d := Deg.ext' fun i => by simp only [Deg.at_add]; omega

/-- The numbers in the leaf are at most `2 ^ cb`. -/
def Contact.Small (cb : ℕ) (t : Contact) : Prop := t.c0.natAbs ≤ 2 ^ cb ∧ t.c1.natAbs ≤ 2 ^ cb ∧ t.c2.natAbs ≤ 2 ^ cb

section
variable {n0 n1 n2 Q u0 u1 u2 : ℤ} {n u : Fin 3 → ℝ} {q : ℝ} {dn du : Deg} {N qn U : ℕ}

theorem Rep.csum {f : Contact → ℤ} {fR : Contact → ℝ} : ∀ {l : List Contact}, (∀ t ∈ l, Rep K d c (f t) (fR t)) →
    Rep K d (l.length * c) (csum f l) (csumR fR l)
  | [], _ => by rw [List.length_nil, zero_mul]; exact Rep.zero
  | t :: l, h => ((h t List.mem_cons_self).add (Rep.csum fun t' ht => h t' (List.mem_cons_of_mem _ ht))).mono (by rw [List.length_cons]; ring_nf; rfl)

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
    Rep K (((du.add du).add dn).add d') ((qn + U) * (qn + U) * (6144 * P.m * (E + 1) * N) * 2 ^ cb) (val P n0 n1 n2 Q u0 u1 u2 S L)
      (psumR (cvR P n q u) s 0 L) := by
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
  have key := Rep.psum (K := K) (d := (du.add du).add dn) (d' := d') (c := 96 * P.m * (A * N) * 2 ^ cb) (fR := cvR P n q u)
    (f := cval P (Local.crs _ _ n1 n2) (Local.crs _ _ n2 n0) (Local.crs _ _ n0 n1) (Local.crs _ _ n1 n2) (Local.crs _ _ n2 n0) (Local.crs _ _ n0 n1)
      (Local.crs _ _ n1 n2) (Local.crs _ _ n2 n0) (Local.crs _ _ n0 n1) _ _ _) hS (L := L) (e := 0) (by omega) hl fun l hl' t ht => by
    obtain ⟨c0, c1, c2⟩ := hc l hl' t ht
    have s0 := ((Rep.dotc (vx_le P t.i) (vy_le P t.i) (vz_le P t.i) (N10.crs N20 h1 h2) (N11.crs N21 h1 h2) (N12.crs N22 h1 h2)).sub
      (Rep.crsc (vy_le P t.j) (vz_le P t.j) m1 m2)).mono (c' := 32 * P.m * (A * N)) (by apply le_of_eq; ring)
    have s1 := ((Rep.dotc (vx_le P t.i) (vy_le P t.i) (vz_le P t.i) (N20.crs N00 h2 h0) (N21.crs N01 h2 h0) (N22.crs N02 h2 h0)).sub
      (Rep.crsc (vz_le P t.j) (vx_le P t.j) m2 m0)).mono (c' := 32 * P.m * (A * N)) (by apply le_of_eq; ring)
    have s2 := ((Rep.dotc (vx_le P t.i) (vy_le P t.i) (vz_le P t.i) (N00.crs N10 h0 h1) (N01.crs N11 h0 h1) (N02.crs N12 h0 h1)).sub
      (Rep.crsc (vx_le P t.j) (vy_le P t.j) m0 m1)).mono (c' := 32 * P.m * (A * N)) (by apply le_of_eq; ring)
    refine ((Rep.dotc c0 c1 c2 s0 s1 s2).mono (c' := 96 * P.m * (A * N) * 2 ^ cb) (by apply le_of_eq; ring)).of_eq ?_
    simp [cvR, Contact.c, vN, vec, vx, vy, vz, turn, qsq, dotProduct, Fin.sum_univ_three, crossProduct, Matrix.vecHead, Matrix.vecTail]
    ring
  refine Rep.mono key ?_
  calc L.length * (64 * (96 * P.m * (A * N) * 2 ^ cb)) ≤ (E + 1) * (64 * (96 * P.m * (A * N) * 2 ^ cb)) := Nat.mul_le_mul_right _ hE
    _ = _ := by ring

/-- `|m|² q² |n|² - (q (n · m) + u · (m × n))²`. -/
def gR (m : Pt) (n : Fin 3 → ℝ) (q : ℝ) (u : Fin 3 → ℝ) : ℝ := (vec m ⬝ᵥ vec m) * q ^ 2 * (n ⬝ᵥ n) - (q * (n ⬝ᵥ vec m) + u ⬝ᵥ (vec m ⨯₃ n)) ^ 2

theorem Rep.gc {m : Pt} (hm0 : m.1.natAbs ≤ 1) (hm1 : m.2.1.natAbs ≤ 1) (hm2 : m.2.2.natAbs ≤ 1)
    (h0 : Rep K dn N n0 (n 0)) (h1 : Rep K dn N n1 (n 1)) (h2 : Rep K dn N n2 (n 2)) (hQ : Rep K du qn Q q)
    (k0 : Rep K du U u0 (u 0)) (k1 : Rep K du U u1 (u 1)) (k2 : Rep K du U u2 (u 2)) :
    Rep K ((du.add dn).add (du.add dn)) ((qn + U) * (qn + U) * (36 * (N * N))) (gc m n0 n1 n2 Q u0 u1 u2) (gR m n q u) := by
  have nn := ((h0.mul h0).add (h1.mul h1)).add (h2.mul h2)
  have z1 := hQ.mul (Rep.dotc hm0 hm1 hm2 h0 h1 h2)
  have z2 := ((k0.mul (Rep.crsc hm1 hm2 h1 h2)).add (k1.mul (Rep.crsc hm2 hm0 h2 h0))).add (k2.mul (Rep.crsc hm0 hm1 h0 h1))
  have z := z1.add z2
  have hmm : (m.1 * m.1 + m.2.1 * m.2.1 + m.2.2 * m.2.2).natAbs ≤ 3 := by
    have b : ∀ {x : ℤ}, x.natAbs ≤ 1 → (x * x).natAbs ≤ 1 := fun h => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul h h
    have := b hm0; have := b hm1; have := b hm2; omega
  have a := ((hQ.mul hQ).mul nn).smul' hmm
  rw [show (du.add du).add (dn.add dn) = (du.add dn).add (du.add dn) from Deg.ext' fun i => by simp only [Deg.at_add]; omega] at a
  refine ((a.sub (z.mul z)).mono ?_).of_eq ?_
  · have : (qn + U) * (qn + U) * (36 * (N * N)) = 3 * (qn * qn * (N * N + N * N + N * N)) +
        (qn * (3 * (1 * N)) + (U * (2 * (1 * N)) + U * (2 * (1 * N)) + U * (2 * (1 * N)))) * (qn * (3 * (1 * N)) + (U * (2 * (1 * N)) + U * (2 * (1 * N)) + U * (2 * (1 * N)))) +
        (18 * (qn * qn * (N * N)) + 36 * (qn * U * (N * N))) := by ring
    omega
  · simp only [gR, vec, dotProduct, Fin.sum_univ_three, crossProduct, LinearMap.mk₂_apply, Matrix.cons_val]; push_cast; ring

/-- The condition of the cell for the mirror `m`, if there is one. -/
def MirrorOK (m : Option Pt) (n : Fin 3 → ℝ) (q : ℝ) (u : Fin 3 → ℝ) : Prop := ∀ v ∈ m, 0 ≤ gR v n q u

theorem mirrorOK_none {m : Option Pt} (h : m = none) {n : Fin 3 → ℝ} {q : ℝ} {u : Fin 3 → ℝ} : MirrorOK m n q u := by
  subst h; exact fun _ h => absurd h (by simp)

/-- An inequality of the cell with a multiple of `v` is enough, if the bound is exact. -/
theorem mirrorOK_some {d : ℕ} {W : List Wall} {n : Fin 3 → ℝ} {q : ℝ} {u : Fin 3 → ℝ} (h : Cell d W n q u) {v : Pt} (c : ℤ) {k : ℕ}
    (hv : .flip 0 (c * v.1, c * v.2.1, c * v.2.2) k ∈ W) (hc : c ≠ 0) (hk : d * k ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2)) : MirrorOK (some v) n q u := by
  intro m hm; obtain rfl := Option.some_injective _ hm
  have h := h _ hv
  have hc : (0 : ℝ) < (c : ℝ) ^ 2 := by positivity
  have hk : (d : ℝ) * k ^ 2 = c ^ 2 * (v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2) := by exact_mod_cast hk
  refine nonneg_of_mul_nonneg_right ?_ hc
  simp only [Wall.Holds, hk] at h
  refine (sub_nonneg.mpr h).trans_eq ?_
  simp only [gR, vec, dotProduct, Fin.sum_univ_three, crossProduct, LinearMap.mk₂_apply, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

theorem gR_scale (m : Pt) (n u : Fin 3 → ℝ) (α q c : ℝ) : gR m (α • n) (c * q) (c • u) = (c * α) ^ 2 * gR m n q u := by
  simp only [gR, dotProduct, Fin.sum_univ_three, crossProduct, LinearMap.mk₂_apply, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]; ring

end

/-! ### The supports -/

/-- `n · (c × (a - b))`. -/
def triZ (n0 n1 n2 : ℤ) (t : Contact) (a b : Pt) : ℤ :=
  tri n0 n1 n2 t.c0 t.c1 t.c2 (Int.sub a.1 b.1) (Int.sub a.2.1 b.2.1) (Int.sub a.2.2 b.2.2)

theorem sumz_eq (f : Pt → ℤ) (z : ℤ) : ∀ l : List Pt, sumz f z l = ∑ k ∈ Finset.range l.length, z ^ k * f (l.getD k (0, 0, 0))
  | [] => rfl
  | v :: l => by
    have : sumz f z (v :: l) = f v + z * sumz f z l := rfl
    rw [this, sumz_eq f z l, List.length_cons, Finset.sum_range_succ', Finset.mul_sum, _root_.add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, one_mul, pow_succ', mul_assoc]

theorem dif_eq (f : Pt → ℤ) (z : ℤ) (j : ℕ) :
    dif P f z j = ∑ k ∈ Finset.range P.pts.length, z ^ k * (f (pick P.pts j) - f (P.pts.getD k (0, 0, 0))) := by
  have : dif P f z j = f (pick P.pts j) * sumz (fun _ => 1) z P.pts - sumz f z P.pts := rfl
  rw [this, sumz_eq, sumz_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tri_eq (n0 n1 n2 z : ℤ) (t : Contact) : tri n0 n1 n2 t.c0 t.c1 t.c2 (dif P (·.1) z t.j) (dif P (·.2.1) z t.j) (dif P (·.2.2) z t.j) =
    ∑ k ∈ Finset.range P.pts.length, z ^ k * triZ n0 n1 n2 t (pick P.pts t.j) (P.pts.getD k (0, 0, 0)) := by
  have ha : ∀ a b : ℤ, Int.add a b = a + b := fun _ _ => rfl
  have hm : ∀ a b : ℤ, Int.mul a b = a * b := fun _ _ => rfl
  have hs : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
  simp only [dif_eq, triZ, tri, dot, crs, ha, hm, hs, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Rep.triZ {n0 n1 n2 : ℤ} {n : Fin 3 → ℝ} {N M cb : ℕ} (h0 : Rep K d N n0 (n 0)) (h1 : Rep K d N n1 (n 1)) (h2 : Rep K d N n2 (n 2)) {t : Contact}
    (ht : t.Small cb) {a b : Pt} (ha : a.1.natAbs ≤ M ∧ a.2.1.natAbs ≤ M ∧ a.2.2.natAbs ≤ M) (hb : b.1.natAbs ≤ M ∧ b.2.1.natAbs ≤ M ∧ b.2.2.natAbs ≤ M) :
    Rep K d (12 * M * N * 2 ^ cb) (triZ n0 n1 n2 t a b) ((n ⨯₃ t.c) ⬝ᵥ (vec a - vec b)) := by
  obtain ⟨c0, c1, c2⟩ := ht
  have sm : ∀ {a b : ℤ}, a.natAbs ≤ M → b.natAbs ≤ M → (Int.sub a b).natAbs ≤ 2 * M := fun {a b} h h' => by
    show (a - b).natAbs ≤ 2 * M; omega
  have x := sm ha.1 hb.1
  have y := sm ha.2.1 hb.2.1
  have z := sm ha.2.2 hb.2.2
  have cr : ∀ {a b a' b' : ℤ}, a.natAbs ≤ 2 ^ cb → b.natAbs ≤ 2 ^ cb → a'.natAbs ≤ 2 * M → b'.natAbs ≤ 2 * M → (Local.crs a b a' b').natAbs ≤ 4 * M * 2 ^ cb := by
    intro a b a' b' h h' h'' h'''
    have e1 := Nat.mul_le_mul h h'''
    have e2 := Nat.mul_le_mul h' h''
    rw [← Int.natAbs_mul] at e1 e2
    have e3 : 2 ^ cb * (2 * M) + 2 ^ cb * (2 * M) = 4 * M * 2 ^ cb := by ring
    show (a * b' - b * a').natAbs ≤ _
    omega
  have e := ((h0.smul' (cr c1 c2 y z)).add (h1.smul' (cr c2 c0 z x))).add (h2.smul' (cr c0 c1 x y))
  have comm : ∀ a b : ℤ, Int.mul a b = Int.mul b a := Int.mul_comm
  unfold Local.triZ tri dot
  rw [comm n0, comm n1, comm n2]
  refine (e.mono (by apply le_of_eq; ring)).of_eq ?_
  have hs : ∀ a b : ℤ, Int.sub a b = a - b := fun _ _ => rfl
  simp [Local.crs, hs, Contact.c, vec, dotProduct, Fin.sum_univ_three, crossProduct]
  ring

end Compact.Local

end
