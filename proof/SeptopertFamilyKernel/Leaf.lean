module

public import MathlibSubset
public import SeptopertFamilyKernel.Bernstein

/-!
# The test of a leaf is correct

`leaf_sound`: if a leaf passes the test, one view and one motion for each ray serve the rays, for all solids of the cube.
-/

@[expose] public section

namespace NearSept.Kernel
open NearSept.Cube Minimality SymOpen SymReq
attribute [local instance] Classical.propDecidable

variable {M : Mem} {t : Fin 3 → ℝ}

/-! ## The columns of a leaf -/

/-- The digit of a column at a view, without the number that is added to all digits. -/
def cv (M : Mem) (x y z : ℕ) (D : Packs → Tr → ℕ → Df) (i : Tr × (ℕ × ℕ × ℕ)) : ℤ :=
  zz (D (packsG M [i.2]) i.1 0) * ((x : ℤ) - 32768) + zz (D (packsG M [i.2]) i.1 1) * ((y : ℤ) - 32768) + zz (D (packsG M [i.2]) i.1 2) * ((z : ℤ) - 32768)

/-- The number that is added to all digits. -/
def ld (x y z : ℕ) : ℕ := (((x.add y).add z).add 163840).mul (2 ^ 59)

variable {n : ℕ} {c : ℤ} {r : Tr → ℕ → ℝ} {D : Packs → Tr → ℕ → Df} {x y z : ℕ} {L : List Tr}

theorem col_rep (hn : n ≤ 8) (h : ∀ s : Tr, ∀ k < 3, Rp M t n c (r s k) fun T => D T s k) :
    (((col (ones L) fun k => gather (fun s => D (packsOf M) s k) L).at x y z : ℕ) : ℤ) = pz (cv M x y z D) (idx L) + (ld x y z : ℕ) * (ones L : ℕ) := by
  have hr : ∀ k < 3, zz (gather (fun s => D (packsOf M) s k) L) = pz (fun i => zz (D (packsG M [i.2]) i.1 k)) (idx L) := fun k hk =>
    gather_rep fun s _ => (h s k hk).rep
  rw [col_at fun k hk => ?_, hr 0 (by norm_num), hr 1 (by norm_num), hr 2 (by norm_num)]
  · unfold ld
    congr 1
    generalize idx L = I
    induction I with
    | nil => simp [pz]
    | cons i I ih => simp only [pz]; rw [← ih]; unfold cv; ring
  · obtain ⟨h1, h2⟩ := gather_le (L := L) fun s _ => (h s k hk).le
    have : n * 2 ^ 56 * ones L ≤ 2 ^ 59 * ones L := Nat.mul_le_mul_right _ (by omega)
    exact ⟨h1.trans this, h2.trans this⟩

theorem cv_le (h : ∀ s : Tr, ∀ k < 3, Rp M t n c (r s k) fun T => D T s k) (hx : x < 65536) (hy : y < 65536) (hz : z < 65536) {i : Tr × (ℕ × ℕ × ℕ)}
    (hi : i.2 ∈ grid) : |cv M x y z D i| ≤ 3 * (c * 2 ^ 15) := by
  have b : ∀ x : ℕ, x < 65536 → |(x : ℤ) - 32768| ≤ 2 ^ 15 := fun x hx => by rw [abs_le]; constructor <;> omega
  exact sum3_le ((h i.1 0 (by norm_num)).dig _ hi) ((h i.1 1 (by norm_num)).dig _ hi) ((h i.1 2 (by norm_num)).dig _ hi) (b x hx) (b y hy) (b z hz)

/-- The view as a real vector. -/
noncomputable def vw (x y z : ℕ) : ℝ³ := I3.real ⟨(x : ℤ) - 32768, (y : ℤ) - 32768, (z : ℤ) - 32768⟩

theorem cv_ev (h : ∀ s : Tr, ∀ k < 3, Rp M t n c (r s k) fun T => D T s k) (s : Tr) : E t (fun g => ((cv M x y z D (s, g) : ℤ) : ℝ)) =
    r s 0 * vw x y z 0 + r s 1 * vw x y z 1 + r s 2 * vw x y z 2 := by
  rw [← (h s 0 (by norm_num)).ev, ← (h s 1 (by norm_num)).ev, ← (h s 2 (by norm_num)).ev]
  simp only [cv, vw, I3.real, E, E1, PiLp.toLp_apply, Matrix.cons_val]
  push_cast; ring

/-! ## The solid -/

/-- The vertex with the number `v`; a number above 6 stands for 6. -/
def vx (v : ℕ) : Fin 7 := if h : v < 6 then ⟨v, by omega⟩ else 6

theorem pt_vx (v : ℕ) : M.pt t (vx v) 0 = X M t v 0 ∧ M.pt t (vx v) 1 = X M t v 1 ∧ M.pt t (vx v) 2 = X M t v 2 := by
  match v with
  | 0 => exact ⟨rfl, rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl, rfl⟩
  | 3 => exact ⟨rfl, rfl, rfl⟩
  | 4 => exact ⟨rfl, rfl, rfl⟩
  | 5 => exact ⟨rfl, rfl, rfl⟩
  | v + 6 =>
    have h : vx (v + 6) = 6 := dite_eq_right (by omega)
    rw [h]
    have h1 : (v + 6).blt 3 = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]; omega
    have h2 : (v + 6).blt 6 = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]; omega
    have h3 : ∀ k, xn (v + 6) k = 4 := fun k => by unfold xn; rw [h1, h2]
    unfold X
    rw [h3, h3, h3]
    exact ⟨rfl, rfl, rfl⟩

theorem area_eq (a b c : ℕ) (w : ℝ³) : det3 (M.pt t (vx b) - M.pt t (vx a)) (M.pt t (vx c) - M.pt t (vx a)) w =
    areaR (ed M t a b) (ed M t a c) 0 * w 0 + areaR (ed M t a b) (ed M t a c) 1 * w 1 + areaR (ed M t a b) (ed M t a c) 2 * w 2 := by
  obtain ⟨a0, a1, a2⟩ := pt_vx (M := M) (t := t) a
  obtain ⟨b0, b1, b2⟩ := pt_vx (M := M) (t := t) b
  obtain ⟨c0, c1, c2⟩ := pt_vx (M := M) (t := t) c
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val, RCLike.inner_apply, conj_trivial,
    a0, a1, a2, b0, b1, b2, c0, c1, c2, areaR, ed]
  ring

/-- The displacement of a vertex. -/
def dsp (d : V6) (c : ℕ) : I3 := disp d (vx c)

theorem dis_eq (e : ℕ → ℝ) (d : V6) (c k : ℕ) : d.a * disR e c 0 k + d.b * disR e c 1 k + d.c * disR e c 2 k + d.d * disR e c 3 k + d.e * disR e c 4 k +
    d.f * disR e c 5 k = (dsp d c).x * norR e 0 k + (dsp d c).y * norR e 1 k + (dsp d c).z * norR e 2 k := by
  match c with
  | 0 => simp [disR, dsp, vx, disp]
  | 1 => simp [disR, dsp, vx, disp]
  | 2 => simp [disR, dsp, vx, disp]; ring
  | 3 => simp [disR, dsp, vx, disp]
  | 4 => simp [disR, dsp, vx, disp]
  | 5 => simp [disR, dsp, vx, disp]; ring
  | c + 6 =>
    have h : vx (c + 6) = 6 := dite_eq_right (by omega)
    simp [disR, dsp, h, disp]

theorem vel_at (d : V6) (m : Motion) (c : ℕ) : ((vel M d m (vx c)).at t) 0 = m.q * (dsp d c).x + (m.o₁ * X M t c 2 - m.o₂ * X M t c 1) + m.t₀ ∧
    ((vel M d m (vx c)).at t) 1 = m.q * (dsp d c).y + (m.o₂ * X M t c 0 - m.o₀ * X M t c 2) + m.t₁ ∧
    ((vel M d m (vx c)).at t) 2 = m.q * (dsp d c).z + (m.o₀ * X M t c 1 - m.o₁ * X M t c 0) + m.t₂ := by
  obtain ⟨c0, c1, c2⟩ := pt_vx (M := M) (t := t) c
  rw [← c0, ← c1, ← c2]
  unfold dsp
  refine ⟨?_, ?_, ?_⟩ <;> simp [vel, L3.at, Mem.pt, L4.addc, L4.comb, L4.ev] <;> ring

/-- Combinations with integers. -/
noncomputable def lc6 (d : V6) (f : ℕ → ℝ) : ℝ := d.a * f 0 + d.b * f 1 + d.c * f 2 + d.d * f 3 + d.e * f 4 + d.f * f 5
noncomputable def lc3 (a b c : ℤ) (f : ℕ → ℝ) : ℝ := a * f 0 + b * f 1 + c * f 2

/-- The inequality of a side, for a displacement and a motion. -/
theorem move_eq (d : V6) (m : Motion) (a b c : ℕ) (w : ℝ³) : det3 (M.pt t (vx b) - M.pt t (vx a)) ((vel M d m (vx c)).at t) w =
    m.q * lc6 d (fun i => disR (ed M t a b) c i 0 * w 0 + disR (ed M t a b) c i 1 * w 1 + disR (ed M t a b) c i 2 * w 2) +
    lc3 m.o₀ m.o₁ m.o₂ (fun j => rotR (ed M t a b) (X M t c) j 0 * w 0 + rotR (ed M t a b) (X M t c) j 1 * w 1 + rotR (ed M t a b) (X M t c) j 2 * w 2) +
    lc3 m.t₀ m.t₁ m.t₂ (fun j => norR (ed M t a b) j 0 * w 0 + norR (ed M t a b) j 1 * w 1 + norR (ed M t a b) j 2 * w 2) := by
  obtain ⟨a0, a1, a2⟩ := pt_vx (M := M) (t := t) a
  obtain ⟨b0, b1, b2⟩ := pt_vx (M := M) (t := t) b
  obtain ⟨v0, v1, v2⟩ := vel_at (M := M) (t := t) d m c
  have h0 := dis_eq (ed M t a b) d c 0
  have h1 := dis_eq (ed M t a b) d c 1
  have h2 := dis_eq (ed M t a b) d c 2
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val, RCLike.inner_apply, conj_trivial,
    a0, a1, a2, b0, b1, b2, v0, v1, v2]
  have e0 : X M t b 0 - X M t a 0 = ed M t a b 0 := rfl
  have e1 : X M t b 1 - X M t a 1 = ed M t a b 1 := rfl
  have e2 : X M t b 2 - X M t a 2 = ed M t a b 2 := rfl
  rw [e0, e1, e2]
  generalize ed M t a b = e at *
  simp only [norR] at h0 h1 h2
  simp only [lc6, lc3, rotR, norR]
  norm_num
  linear_combination -(m.q : ℝ) * w 0 * h0 - (m.q : ℝ) * w 1 * h1 - (m.q : ℝ) * w 2 * h2

/-! ## The outline -/

/-- The triangle that catches the vertex `c`. -/
def KHold.tri (c : ℕ) : KHold → Fin 3 → Fin 7
  | .inner a b d => ![vx a, vx b, vx d]
  | .corner a b => ![vx c, vx a, vx b]

/-- What the outline claims for the vertex `c`: `A` holds for its triangles, and `B` for the sides that bound its motion. -/
def KHold.Ok (A B : Tr → Prop) (c : ℕ) : KHold → Prop
  | .inner a b d => A ⟨d, a, b⟩ ∧ A ⟨c, a, b⟩ ∧ A ⟨c, b, d⟩ ∧ A ⟨c, d, a⟩
  | .corner a b => A ⟨b, c, a⟩ ∧ B ⟨c, c, a⟩ ∧ B ⟨c, b, c⟩

theorem ok_of {A B : Tr → Prop} : ∀ {H : List KHold} {c : ℕ}, (∀ s ∈ lefts H c, A s) → (∀ s ∈ moves H c, B s) → ∀ i (hi : i < H.length), (H[i]).Ok A B (c + i)
  | [], _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | .inner a b d :: H, c, h, h', i, hi => by
    simp only [lefts, List.forall_mem_cons] at h
    simp only [moves] at h'
    cases i with
    | zero => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    | succ i => rw [Nat.add_succ, ← Nat.succ_add]; exact ok_of h.2.2.2.2 h' i (by simpa using hi)
  | .corner a b :: H, c, h, h', i, hi => by
    simp only [lefts, List.forall_mem_cons] at h
    simp only [moves, List.forall_mem_cons] at h'
    cases i with
    | zero => exact ⟨h.1, h'.1, h'.2.1⟩
    | succ i => rw [Nat.add_succ, ← Nat.succ_add]; exact ok_of h.2 h'.2.2 i (by simpa using hi)

theorem KHold.Ok.opening {w v : ℝ³} {c : ℕ} : ∀ {C : KHold},
    C.Ok (fun s => 0 < det3 (M.pt t (vx s.b) - M.pt t (vx s.a)) (M.pt t (vx s.c) - M.pt t (vx s.a)) w)
      (fun s => s.c = c → 0 < det3 (M.pt t (vx s.b) - M.pt t (vx s.a)) v w) c →
    0 < det3 (M.pt t (C.tri c 1) - M.pt t (C.tri c 0)) (M.pt t (C.tri c 2) - M.pt t (C.tri c 0)) w ∧
    LeftOf (M.pt t) w v (vx c) (C.tri c 0) (C.tri c 1) ∧ LeftOf (M.pt t) w v (vx c) (C.tri c 1) (C.tri c 2) ∧ LeftOf (M.pt t) w v (vx c) (C.tri c 2) (C.tri c 0)
  | .inner _ _ _, h => ⟨h.1, .inl h.2.1, .inl h.2.2.1, .inl h.2.2.2⟩
  | .corner _ _, h => ⟨h.1, .inr ⟨.inl rfl, h.2.1 rfl⟩, .inl ((det3_turn _ _ _ _).symm ▸ h.1), .inr ⟨.inr rfl, h.2.2 rfl⟩⟩

theorem seven_length : ∀ {H : List KHold}, seven H = true → H.length = 7
  | [_, _, _, _, _, _, _], _ => rfl
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h | [_, _, _, _, _, _], h => by simp [seven] at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp [seven] at h

/-! ## The leaf -/

def facD (i : ℕ) (T : Packs) (s : Tr) (k : ℕ) : Df := T.dis s.c s.a s.b i k
def facR (i : ℕ) (T : Packs) (s : Tr) (k : ℕ) : Df := T.rot s.c s.a s.b i k
def facN (i : ℕ) (T : Packs) (s : Tr) (k : ℕ) : Df := T.nor s.a s.b i k
def facA (T : Packs) (s : Tr) (k : ℕ) : Df := T.area s.a s.b s.c k

/-- The column for `D` at a view. -/
def colAt (T : Packs) (L : List Tr) (x y z : ℕ) (D : Packs → Tr → ℕ → Df) : ℕ := (col (ones L) fun k => gather (fun s => D T s k) L).at x y z

/-- What the test of a leaf says. -/
theorem leaf_tests {T : Packs} {H : List (List KHold)} {N : ℕ} {R : List Ra} (h : leaf T H N R = true) : ∃ (C : List KHold) (x y z D' : ℕ), C.length = 7 ∧
    x < 65536 ∧ y < 65536 ∧ z < 65536 ∧
    nonneg ((ones (lefts C 0)).mul (2 ^ 111)) (colAt T (lefts C 0) x y z facA) (((ld x y z).add 1).mul (ones (lefts C 0))) = true ∧
    Kernel.rays (view (ones (moves C 0)) ((ones (moves C 0)).mul (2 ^ 111)) (ld x y z) (colAt T (moves C 0) x y z (facD 0)) (colAt T (moves C 0) x y z (facD 1))
      (colAt T (moves C 0) x y z (facD 2)) (colAt T (moves C 0) x y z (facD 3)) (colAt T (moves C 0) x y z (facD 4)) (colAt T (moves C 0) x y z (facD 5))
      (colAt T (moves C 0) x y z (facR 0)) (colAt T (moves C 0) x y z (facR 1)) (colAt T (moves C 0) x y z (facR 2)) (colAt T (moves C 0) x y z (facN 0))
      (colAt T (moves C 0) x y z (facN 1)) (colAt T (moves C 0) x y z (facN 2))) R D' = true := by
  unfold leaf at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h0, h⟩ := h
  unfold tab at h
  simp only [fN_eq, Bool.and_eq_true] at h
  exact ⟨_, _, _, _, _, seven_length h0, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), h.1, h.2⟩

theorem lefts_pos (hM : small M = true) (ht : ∀ i, |t i| ≤ 1) (hx : x < 65536) (hy : y < 65536) (hz : z < 65536)
    (h : nonneg ((ones L).mul (2 ^ 111)) (colAt (packsOf M) L x y z facA) (((ld x y z).add 1).mul (ones L)) = true) : ∀ s ∈ L,
    0 < det3 (M.pt t (vx s.b) - M.pt t (vx s.a)) (M.pt t (vx s.c) - M.pt t (vx s.a)) (vw x y z) := by
  have hr : ∀ s : Tr, ∀ k < 3, Rp M t 4 (2 ^ 57) (areaR (ed M t s.a s.b) (ed M t s.a s.c) k) fun T => facA T s k := fun s k _ => rp_area hM s.a s.b s.c k
  have key := nonneg_spec (F := fun i => cv M x y z facA i + -1) (ones_eq L) h (fun i hi => ?_) ?_
  · intro s hs
    have h1 : ∀ g ∈ grid, (1 : ℝ) ≤ ((cv M x y z facA (s, g) : ℤ) : ℝ) := fun g hg => by
      have := key (s, g) (mem_idx hg hs)
      exact_mod_cast (by linarith : (1 : ℤ) ≤ cv M x y z facA (s, g))
    have h2 := E_ge ht h1
    rw [cv_ev hr] at h2
    rw [area_eq]
    exact one_pos.trans_le h2
  · have := cv_le hr hx hy hz (of_mem_idx hi).2
    rw [abs_le] at this
    rw [abs_lt]; constructor <;> linarith
  · have h1 : ((((ld x y z).add 1).mul (ones L) : ℕ) : ℤ) = ((ld x y z : ℕ) + 1) * (ones L : ℕ) := by
      change (((ld x y z + 1) * ones L : ℕ) : ℤ) = _
      push_cast; ring
    have h2 := pz_mul (-1) (fun _ => 1) (idx L)
    rw [mul_one, ← pz_ones, ← ones_eq] at h2
    rw [pz_add, h2, colAt, col_rep (by norm_num) hr, h1]
    ring

theorem moves_pos (hM : small M = true) (ht : ∀ i, |t i| ≤ 1) (hx : x < 65536) (hy : y < 65536) (hz : z < 65536) {K : List V6} {e : Ra} (he : GR K e)
    {k m g n p0 p1 p2 t0 t1 t2 : ℕ} (l0 : p0 < 2 * n) (l1 : p1 < 2 * n) (l2 : p2 < 2 * n) (l3 : t0 < 2 * n) (l4 : t1 < 2 * n) (l5 : t2 < 2 * n)
    (h : ray (view (ones L) ((ones L).mul (2 ^ 111)) (ld x y z) (colAt (packsOf M) L x y z (facD 0)) (colAt (packsOf M) L x y z (facD 1))
      (colAt (packsOf M) L x y z (facD 2)) (colAt (packsOf M) L x y z (facD 3)) (colAt (packsOf M) L x y z (facD 4)) (colAt (packsOf M) L x y z (facD 5))
      (colAt (packsOf M) L x y z (facR 0)) (colAt (packsOf M) L x y z (facR 1)) (colAt (packsOf M) L x y z (facR 2)) (colAt (packsOf M) L x y z (facN 0))
      (colAt (packsOf M) L x y z (facN 1)) (colAt (packsOf M) L x y z (facN 2))) e k m g n p0 p1 p2 t0 t1 t2 = true) : ∀ s ∈ L,
    0 < det3 (M.pt t (vx s.b) - M.pt t (vx s.a)) ((vel M (rv e) ⟨k, m * ((p0 : ℤ) - n), m * ((p1 : ℤ) - n), m * ((p2 : ℤ) - n), g * ((t0 : ℤ) - n),
      g * ((t1 : ℤ) - n), g * ((t2 : ℤ) - n)⟩ (vx s.c)).at t) (vw x y z) := by
  have hD : ∀ i < 6, ∀ s : Tr, ∀ k < 3, Rp M t 1 (2 ^ 28) (disR (ed M t s.a s.b) s.c i k) fun T => facD i T s k := fun i hi s k hk =>
    rp_dis hM s.c s.a s.b hi hk
  have hR : ∀ i, ∀ s : Tr, ∀ k < 3, Rp M t 4 (2 ^ 57) (rotR (ed M t s.a s.b) (X M t s.c) i k) fun T => facR i T s k := fun i s k _ =>
    rp_rot hM s.c s.a s.b i k
  have hN : ∀ i < 3, ∀ s : Tr, ∀ k < 3, Rp M t 1 (2 ^ 28) (norR (ed M t s.a s.b) i k) fun T => facN i T s k := fun i hi s k hk => rp_nor hM s.a s.b hi hk
  have rD := fun i hi => col_rep (L := L) (x := x) (y := y) (z := z) (by norm_num) (hD i hi)
  have rR := fun i => col_rep (L := L) (x := x) (y := y) (z := z) (by norm_num) (hR i)
  have rN := fun i hi => col_rep (L := L) (x := x) (y := y) (z := z) (by norm_num) (hN i hi)
  have key := ray_spec (ones_eq L) (rD 0 (by norm_num)) (rD 1 (by norm_num)) (rD 2 (by norm_num)) (rD 3 (by norm_num)) (rD 4 (by norm_num))
    (rD 5 (by norm_num)) (rR 0) (rR 1) (rR 2) (rN 0 (by norm_num)) (rN 1 (by norm_num)) (rN 2 (by norm_num)) (fun i hi => by
      have hg := (of_mem_idx hi).2
      have b1 := fun j hj => (cv_le (hD j hj) hx hy hz hg).trans (by norm_num : (3 * (2 ^ 28 * 2 ^ 15) : ℤ) ≤ 3 * 2 ^ 43)
      have b2 := fun j => (cv_le (hR j) hx hy hz hg).trans (by norm_num : (3 * (2 ^ 57 * 2 ^ 15) : ℤ) ≤ 3 * 2 ^ 72)
      have b3 := fun j hj => (cv_le (hN j hj) hx hy hz hg).trans (by norm_num : (3 * (2 ^ 28 * 2 ^ 15) : ℤ) ≤ 3 * 2 ^ 43)
      exact ⟨⟨b1 0 (by norm_num), b1 1 (by norm_num), b1 2 (by norm_num), b1 3 (by norm_num), b1 4 (by norm_num), b1 5 (by norm_num)⟩,
        ⟨b2 0, b2 1, b2 2⟩, b3 0 (by norm_num), b3 1 (by norm_num), b3 2 (by norm_num)⟩) he.sum he.s l0 l1 l2 l3 l4 l5 h
  intro s hs
  have h1 := E_ge ht (c := 1) (f := fun g' => (k : ℝ) * (crd e 0 * cv M x y z (facD 0) (s, g') + crd e 1 * cv M x y z (facD 1) (s, g') +
      crd e 2 * cv M x y z (facD 2) (s, g') + crd e 3 * cv M x y z (facD 3) (s, g') + crd e 4 * cv M x y z (facD 4) (s, g') + crd e 5 * cv M x y z (facD 5) (s, g')) +
      m * (((p0 : ℝ) - n) * cv M x y z (facR 0) (s, g') + ((p1 : ℝ) - n) * cv M x y z (facR 1) (s, g') + ((p2 : ℝ) - n) * cv M x y z (facR 2) (s, g')) +
      g * (((t0 : ℝ) - n) * cv M x y z (facN 0) (s, g') + ((t1 : ℝ) - n) * cv M x y z (facN 1) (s, g') + ((t2 : ℝ) - n) * cv M x y z (facN 2) (s, g')))
    fun g' hg => by exact_mod_cast key (s, g') (mem_idx hg hs)
  simp only [E_add, E_mul, cv_ev (hR _), cv_ev (hD 0 (by norm_num)), cv_ev (hD 1 (by norm_num)), cv_ev (hD 2 (by norm_num)), cv_ev (hD 3 (by norm_num)),
    cv_ev (hD 4 (by norm_num)), cv_ev (hD 5 (by norm_num)), cv_ev (hN 0 (by norm_num)), cv_ev (hN 1 (by norm_num)), cv_ev (hN 2 (by norm_num))] at h1
  rw [move_eq]
  refine one_pos.trans_le (h1.trans_eq ?_)
  simp only [rv, lc6, lc3]
  push_cast
  ring

theorem det3_zero (a b : ℝ³) : det3 a b 0 = 0 := by simp [det3]

/-- **A leaf.** One view, and a motion for each ray. -/
theorem leaf_sound (hM : small M = true) {H : List (List KHold)} {N : ℕ} {K : List V6} {R : List Ra} (hR : ∀ r ∈ R, GR K r)
    (h : leaf (packsOf M) H N R = true) (ht : ∀ i, |t i| ≤ 1) : ∃ w : ℝ³, w ≠ 0 ∧ ∃ T : Fin 7 → Fin 3 → Fin 7, ∀ x ∈ vecs R, ∃ ω τ,
      Opening (permMat ps12) ss12 w T (M.pt t) (-oddD (velA x) (velB x)) ω τ := by
  obtain ⟨C, x, y, z, D', hC, hx, hy, hz, h1, h2⟩ := leaf_tests h
  have hl := lefts_pos (t := t) hM ht hx hy hz h1
  have e : ∀ j : Fin 7, vx j.val = j := by decide
  have hlt : ∀ j : Fin 7, (ss12 j).val < C.length := fun j => by rw [hC]; exact (ss12 j).isLt
  refine ⟨vw x y z, ?_, fun j => (C[(ss12 j).val]'(hlt j)).tri (ss12 j).val, ?_⟩
  · intro hw
    have h3 : ∃ s, s ∈ lefts C 0 := by
      match C, hC with
      | .inner _ _ _ :: _, _ => exact ⟨_, List.mem_cons_self⟩
      | .corner _ _ :: _, _ => exact ⟨_, List.mem_cons_self⟩
    obtain ⟨s, hs⟩ := h3
    have := hl s hs
    rw [hw, det3_zero] at this
    exact lt_irrefl _ this
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨k, m, g, n, p0, p1, p2, t0, t1, t2, hk, l0, l1, l2, l3, l4, l5, h3⟩ := rays_spec h2 r hr
    have hm := moves_pos (t := t) hM ht hx hy hz (hR r hr) l0 l1 l2 l3 l4 l5 h3
    generalize hmo : (⟨k, m * ((p0 : ℤ) - n), m * ((p1 : ℤ) - n), m * ((p2 : ℤ) - n), g * ((t0 : ℤ) - n),
      g * ((t1 : ℤ) - n), g * ((t2 : ℤ) - n)⟩ : Motion) = mo at hm
    have hq : (0 : ℝ) < mo.q := by rw [← hmo]; exact Int.cast_pos.mpr (Int.natCast_pos.mpr hk)
    have ho : Opening (permMat ps12) ss12 (vw x y z) (fun j => (C[(ss12 j).val]'(hlt j)).tri (ss12 j).val) (M.pt t)
        ((-(mo.q / 2 : ℝ)) • oddD (velA (rv r).vec) (velB (rv r).vec))
        !₂[(mo.o₀ : ℝ), (mo.o₁ : ℝ), (mo.o₂ : ℝ)] !₂[(mo.t₀ : ℝ), (mo.t₁ : ℝ), (mo.t₂ : ℝ)] := by
      intro j
      rw [openVel_eq]
      have h4 := ok_of (A := fun s => 0 < det3 (M.pt t (vx s.b) - M.pt t (vx s.a)) (M.pt t (vx s.c) - M.pt t (vx s.a)) (vw x y z))
        (B := fun s => s.c = (ss12 j).val → 0 < det3 (M.pt t (vx s.b) - M.pt t (vx s.a)) ((vel M (rv r) mo (ss12 j)).at t) (vw x y z)) hl
        (fun s hs hc => by have := hm s hs; rwa [hc, e] at this) (ss12 j).val (hlt j)
      rw [Nat.zero_add] at h4
      have h5 := h4.opening
      rw [e] at h5
      exact h5
    have h2 := ho.combo (α := 2 / mo.q) (β := 0) (by positivity) le_rfl (by positivity) ho
    have e : (2 / mo.q : ℝ) • ((-(mo.q / 2 : ℝ)) • oddD (velA (rv r).vec) (velB (rv r).vec)) +
        (0 : ℝ) • ((-(mo.q / 2 : ℝ)) • oddD (velA (rv r).vec) (velB (rv r).vec)) = -oddD (velA (rv r).vec) (velB (rv r).vec) := by
      rw [zero_smul, add_zero, smul_smul, ← neg_one_smul ℝ (oddD _ _)]
      congr 1
      field_simp
    rw [e] at h2
    exact ⟨_, _, h2⟩

end NearSept.Kernel
