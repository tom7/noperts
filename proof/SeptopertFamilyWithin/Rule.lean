module

public import MathlibSubset
public import SeptopertFamilyWithin.Leaf

/-!
# What the test of a rule says

`Checked` is the content of the test of a rule, in terms of integers and polynomials.  `rule_spec` proves it from the program.
-/

@[expose] public section

namespace NearSept.Within
open NearSept.Cube

/-! ## Outlines -/

/-- A test of an outline as a statement about vertices. -/
def KHold.hold : KHold → Hold
  | .inner a b d => .inner (fin7 a) (fin7 b) (fin7 d)
  | .corner a b => .corner (fin7 a) (fin7 b)

/-- The triangles for the vertex `c`. -/
def leftsAt (c : ℕ) : KHold → List Tr
  | .inner a b d => [⟨d, a, b⟩, ⟨c, a, b⟩, ⟨c, b, d⟩, ⟨c, d, a⟩]
  | .corner a b => [⟨b, c, a⟩]

/-- The sides that bound the motion of the vertex `c`. -/
def movesAt (c : ℕ) : KHold → List Tr
  | .inner .. => []
  | .corner a b => [⟨c, c, a⟩, ⟨c, b, c⟩]

theorem lefts_eq : ∀ (C : List KHold) (c : ℕ), lefts C c = (C.zipIdx c).flatMap fun k => leftsAt k.2 k.1
  | [], _ => rfl
  | .inner .. :: C, c | .corner .. :: C, c => by rw [lefts, lefts_eq C]; rfl

theorem moves_eq : ∀ (C : List KHold) (c : ℕ), moves C c = (C.zipIdx c).flatMap fun k => movesAt k.2 k.1
  | [], _ => rfl
  | .inner .. :: C, c | .corner .. :: C, c => by rw [moves, moves_eq C]; rfl

section
variable {C : List KHold} (h : outline C = true)
include h

theorem outline_length : C.length = 7 := by
  simp only [outline, Bool.and_eq_true] at h
  exact Nat.eq_of_beq_eq_true h.1

/-- How the vertex `c` is caught. -/
def catch7 (C : List KHold) (c : Fin 7) : KHold := C.getD c (.corner 0 0)

theorem catch_mem (c : Fin 7) : (catch7 C c, (c : ℕ)) ∈ C.zipIdx 0 := by
  have hc : (c : ℕ) < C.length := by rw [outline_length h]; exact c.isLt
  rw [List.mem_zipIdx_iff_getElem?, catch7, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl

theorem left_mem (c : Fin 7) : ∀ s ∈ leftsAt c (catch7 C c), s ∈ lefts C 0 := fun _ hs => by
  rw [lefts_eq]; exact List.mem_flatMap.mpr ⟨_, catch_mem h c, hs⟩

theorem move_mem (c : Fin 7) : ∀ s ∈ movesAt c (catch7 C c), s ∈ moves C 0 := fun _ hs => by
  rw [moves_eq]; exact List.mem_flatMap.mpr ⟨_, catch_mem h c, hs⟩

theorem outline_get {k : KHold × ℕ} (hk : k ∈ C.zipIdx 0) : k.2 < 7 ∧ k.1.ok = true := by
  obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx hk
  have hl := outline_length h
  simp only [outline, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨by omega, h3 ▸ h.2 _ (List.getElem_mem _)⟩

theorem lefts_ok : ∀ s ∈ lefts C 0, s.Ok := fun s hs => by
  rw [lefts_eq] at hs
  obtain ⟨⟨k, c⟩, hk, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨hc, hk⟩ := outline_get h hk
  cases k <;> simp only [KHold.ok, Bool.and_eq_true, Nat.blt_eq] at hk <;> simp only [leftsAt, List.mem_cons, List.not_mem_nil, or_false] at hs
  · rcases hs with rfl | rfl | rfl | rfl <;> simp only [Tr.Ok] <;> omega
  · subst hs; simp only [Tr.Ok]; omega

theorem moves_ok : ∀ s ∈ moves C 0, s.Ok := fun s hs => by
  rw [moves_eq] at hs
  obtain ⟨⟨k, c⟩, hk, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨hc, hk⟩ := outline_get h hk
  cases k <;> simp only [KHold.ok, Bool.and_eq_true, Nat.blt_eq] at hk <;> simp only [movesAt, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> simp only [Tr.Ok] <;> omega
end

/-! ## The map -/

/-- The angular velocities in the center of the box. -/
def omC (m : Fin 6 → Mo) (q : Fin 6) : Fin 3 → ℤ := ![zz (m q).x.c, zz (m q).y.c, zz (m q).z.c]
/-- The velocities in the center of the box. -/
def taC (m : Fin 6 → Mo) (q : Fin 6) : Fin 3 → ℤ := ![zz (m q).u.c, zz (m q).v.c, zz (m q).w.c]

/-- The sum of the squares of the coefficients. -/
def Af.dq (u : Af) : ℤ := zz u.x ^ 2 + zz u.y ^ 2 + zz u.z ^ 2

theorem sq'_eq (u : Af) : (u.sq' : ℤ) = u.dq := by
  change ((u.x.sq + u.y.sq + u.z.sq : ℕ) : ℤ) = _
  push_cast; rw [zz_sq, zz_sq, zz_sq]; rfl

theorem sizes_spec (m : Fin 6 → Mo) {o o' u' : ℕ} (h : sizes [m 0, m 1, m 2, m 3, m 4, m 5] = ⟨o, o', u'⟩) :
    (o : ℤ) = ∑ q, dt (omC m q) (omC m q) ∧ (o' : ℤ) = ∑ q, ((m q).x.dq + (m q).y.dq + (m q).z.dq) ∧
      (u' : ℤ) = ∑ q, ((m q).u.dq + (m q).v.dq + (m q).w.dq) := by
  simp only [sizes, Sz.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp only [Fin.sum_univ_six, Nat.add_eq]
  push_cast
  simp only [zz_sq, sq'_eq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [dt, omC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · ring
  · ring

/-- `N` times the velocity of the vertex `c` in the picture, in the center of the box, for the unit vector `q`. -/
def velC (M : Mem) (w : Fin 3 → ℤ) (N : ℤ) (m : Fin 6 → Mo) (q : Fin 6) (c : Fin 7) : Fin 3 → ℤ :=
  crs w (N • mv q c + crs (omC m q) (cen M c) + (2 ^ 27 : ℤ) • taC m q)

theorem turns_eq (w : D3) (s : Df) (k : List Tu → Bool) : ∀ L : List Mo, turns w s L k =
    k (L.map fun m => ⟨⟨m.x.c, m.y.c, m.z.c⟩, w.dot ⟨m.x.c, m.y.c, m.z.c⟩, w.cross (.smul s ⟨m.u.c, m.v.c, m.w.c⟩)⟩)
  | [] => rfl
  | m :: L => by rw [turns, fD3_eq, fD_eq, fD3_eq, turns_eq w s _ L]; rfl

theorem z3_move {W : D3} {w : Fin 3 → ℤ} (hW : z3 W = w) (N : ℕ) (q : Fin 6) : ∀ c, z3 (move (W.cross ⟨⟨N, 0⟩, .zero, .zero⟩) (W.cross ⟨.zero, ⟨N, 0⟩, .zero⟩)
    (W.cross ⟨.zero, .zero, ⟨N, 0⟩⟩) c q) = crs w ((N : ℤ) • mv q c)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => by
    subst hW
    funext i
    fin_cases q <;> fin_cases i <;> simp [move, mv, z3, D3.neg, D3.cross, D3.zero, zz_add, zz_neg, zz_mul, zz_nat, zz_zero, crs]
  | c + 7 => by
    funext i
    have : move (W.cross ⟨⟨N, 0⟩, .zero, .zero⟩) (W.cross ⟨.zero, ⟨N, 0⟩, .zero⟩) (W.cross ⟨.zero, .zero, ⟨N, 0⟩⟩) (c + 7) q = .zero := rfl
    rw [this, z3_zero]
    fin_cases i <;> simp [mv, crs]

theorem vel_eq (w k o t v : Fin 3 → ℤ) : dt w k • o + -dt w o • k + (crs w ((2 ^ 27 : ℤ) • t) + crs w v) = crs w (v + crs o k + (2 ^ 27 : ℤ) • t) := by
  funext i
  fin_cases i <;> simp only [crs, dt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.zero_eta, Fin.mk_one] <;> ring

theorem speed_spec {W : D3} {w : Fin 3 → ℤ} (hW : z3 W = w) (M : Mem) (N : ℕ) (m : Fin 6 → Mo) (c : Fin 7) {T : List Tu} {E : ℕ} (hE : E = 2 ^ 27)
    (hT : T = [m 0, m 1, m 2, m 3, m 4, m 5].map fun m => ⟨⟨m.x.c, m.y.c, m.z.c⟩, W.dot ⟨m.x.c, m.y.c, m.z.c⟩, W.cross (.smul ⟨E, 0⟩ ⟨m.u.c, m.v.c, m.w.c⟩)⟩) :
    (speed (W.cross ⟨⟨N, 0⟩, .zero, .zero⟩) (W.cross ⟨.zero, ⟨N, 0⟩, .zero⟩) (W.cross ⟨.zero, .zero, ⟨N, 0⟩⟩) (vx (vertsL M) c).c
      (W.dot (vx (vertsL M) c).c) c T 0 : ℤ) = ∑ q, dt (velC M w N m q c) (velC M w N m q c) := by
  have key : ∀ (m₀ : Mo) (q : Fin 6) (i : ℕ), m₀ = m q → i = q → z3 (((D3.smul (W.dot (vx (vertsL M) c).c) ⟨m₀.x.c, m₀.y.c, m₀.z.c⟩).add
      (.smul (W.dot ⟨m₀.x.c, m₀.y.c, m₀.z.c⟩).neg (vx (vertsL M) c).c)).add ((W.cross (.smul ⟨E, 0⟩ ⟨m₀.u.c, m₀.v.c, m₀.w.c⟩)).add
      (move (W.cross ⟨⟨N, 0⟩, .zero, .zero⟩) (W.cross ⟨.zero, ⟨N, 0⟩, .zero⟩) (W.cross ⟨.zero, .zero, ⟨N, 0⟩⟩) c i))) = velC M w N m q c := by
    rintro _ q _ rfl rfl
    have e1 : z3 ⟨(m q).x.c, (m q).y.c, (m q).z.c⟩ = omC m q := rfl
    have e2 : z3 ⟨(m q).u.c, (m q).v.c, (m q).w.c⟩ = taC m q := rfl
    rw [z3_add, z3_add, z3_add, z3_smul, z3_smul, z3_cross, z3_smul, zz_neg, zz_dot, zz_dot, z3_move hW, e1, e2, (vx_verts M c).1, hW, velC,
      show zz ⟨E, 0⟩ = 2 ^ 27 by simp [zz, hE]]
    exact vel_eq ..
  subst hT
  simp only [List.map_cons, List.map_nil, speed, fD3_eq, fN_eq, Nat.add_eq]
  push_cast
  simp only [z3_sq, Fin.sum_univ_six]
  rw [key (m 0) 0 0 rfl rfl, key (m 1) 1 1 rfl rfl, key (m 2) 2 2 rfl rfl, key (m 3) 3 3 rfl rfl, key (m 4) 4 4 rfl rfl, key (m 5) 5 5 rfl rfl]
  ring

theorem speeds_spec {w x y z : D3} {d : ℕ} {L : List Tu} : ∀ {V : List Vx} {c : ℕ} {k : List ℕ → Bool}, speeds w x y z d L V c k = true →
    ∃ S, k S = true ∧ ∀ i < V.length, nth 0 S i = rootUp (speed x y z (vx V i).c (w.dot (vx V i).c) (c + i) L 0) + d
  | [], _, _, h => ⟨_, h, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | v :: V, c, k, h => by
    simp only [speeds, fD_eq, fN_eq] at h
    obtain ⟨S, h, hS⟩ := speeds_spec h
    refine ⟨_, h, fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i =>
      have := hS i (by simpa using hi)
      rwa [show c.succ + i = c + (i + 1) by omega] at this

theorem le_largest : ∀ (S : List ℕ) (i : ℕ), nth 0 S i ≤ largest S
  | [], _ => Nat.zero_le _
  | n :: S, i => by
    have h : n ≤ largest (n :: S) ∧ largest S ≤ largest (n :: S) := by
      rw [largest, fN_eq]
      split
      · next h => exact ⟨Nat.le_of_ble_eq_true h, le_rfl⟩
      · next h => exact ⟨le_rfl, (not_le.mp fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; exact absurd h (by decide)).le⟩
    cases i with
    | zero => exact h.1
    | succ i => exact (le_largest S i).trans h.2

/-! ## Decoding -/

theorem afAt_spec {b d g D : ℕ} (hb : b < 16) (hd : d + g ≤ 17) {k : Af → ℕ → Bool} (h : afAt b d g D k = true) : ∃ u D', u.Small ∧ k u D' = true := by
  simp only [afAt, fD_eq, fN_eq] at h
  refine ⟨_, _, ?_, h⟩
  have co : ∀ D : ℕ, |zz ⟨(D.mod (Nat.pow 2 d)).shiftLeft g, Nat.shiftLeft 1 ((d.sub 1).add g)⟩| ≤ 2 ^ 17 := fun D => by
    have h1 : D % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2 : D % 2 ^ d * 2 ^ g ≤ 2 ^ 17 := by
      calc _ ≤ 2 ^ d * 2 ^ g := Nat.mul_le_mul_right _ h1.le
        _ = 2 ^ (d + g) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hd
    have h3 : 2 ^ (d - 1 + g) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 := Nat.two_pow_pos (d - 1 + g)
    change |(((D % 2 ^ d) <<< g : ℕ) : ℤ) - ((1 <<< (d - 1 + g) : ℕ) : ℤ)| ≤ _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, abs_le]
    omega
  have cc : |zz ⟨D.mod (Nat.pow 2 b), Nat.pow 2 (b.sub 1)⟩| ≤ 2 ^ 15 := by
    have h1 : D % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2 : 2 ^ b ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (b - 1) ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 := Nat.two_pow_pos (b - 1)
    change |((D % 2 ^ b : ℕ) : ℤ) - ((2 ^ (b - 1) : ℕ) : ℤ)| ≤ _
    rw [abs_le]; omega
  exact (add_le_add (add_le_add (add_le_add cc (co _)) (co _)) (co _)).trans (by norm_num : (2 : ℤ) ^ 15 + 2 ^ 17 + 2 ^ 17 + 2 ^ 17 ≤ 2 ^ 19)

theorem zero_small : Af.zero.Small := by unfold Af.Small; decide

theorem moAt_spec {j b d g D : ℕ} (hb : b < 16) (hd : d + g ≤ 17) {k : Mo → ℕ → Bool} (h : moAt j b d g D k = true) : ∃ m D', m.Small ∧ k m D' = true := by
  unfold moAt at h
  obtain ⟨x, _, hx, h⟩ := afAt_spec hb hd h
  obtain ⟨y, _, hy, h⟩ := afAt_spec hb hd h
  obtain ⟨z, _, hz, h⟩ := afAt_spec hb hd h
  obtain ⟨u, _, hu, h⟩ := afAt_spec hb hd h
  obtain ⟨v, _, hv, h⟩ := afAt_spec hb hd h
  match j, h with
  | 0, h => exact ⟨⟨x, y, z, .zero, u, v⟩, _, ⟨hx, hy, hz, zero_small, hu, hv⟩, h⟩
  | 1, h => exact ⟨⟨x, y, z, u, .zero, v⟩, _, ⟨hx, hy, hz, hu, zero_small, hv⟩, h⟩
  | _ + 2, h => exact ⟨⟨x, y, z, u, v, .zero⟩, _, ⟨hx, hy, hz, hu, hv, zero_small⟩, h⟩

theorem mosAt_spec {j b d g : ℕ} (hb : b < 16) (hd : d + g ≤ 17) : ∀ {n D : ℕ} {k : List Mo → Bool}, mosAt j b d g n D k = true →
    ∃ L, L.length = n ∧ (∀ m ∈ L, m.Small) ∧ k L = true
  | 0, _, _, h => ⟨_, rfl, fun _ h => absurd h List.not_mem_nil, h⟩
  | n + 1, D, k, h => by
    obtain ⟨m, _, hm, h⟩ := moAt_spec hb hd h
    obtain ⟨L, hl, hL, h⟩ := mosAt_spec hb hd h
    exact ⟨_, by rw [List.length_cons, hl], List.forall_mem_cons.mpr ⟨hm, hL⟩, h⟩

theorem mos_spec {j b d g D : ℕ} (hb : b < 16) (hd : d + g ≤ 17) {k : List Mo → Bool} (h : mosAt j b d g 6 D k = true) :
    ∃ m : Fin 6 → Mo, (∀ q, (m q).Small) ∧ k [m 0, m 1, m 2, m 3, m 4, m 5] = true := by
  obtain ⟨L, hl, hL, h⟩ := mosAt_spec hb hd h
  match L, hl with
  | [m₀, m₁, m₂, m₃, m₄, m₅], _ =>
    simp only [List.forall_mem_cons] at hL
    obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := hL
    exact ⟨![m₀, m₁, m₂, m₃, m₄, m₅], fun q => by fin_cases q; exacts [h0, h1, h2, h3, h4, h5], h⟩

/-! ## The rule -/

/-- The content of the test of a rule: the view `w`, the unit `1 / N` of the map `m`, the outline `C`, the largest distance `s` that a vertex moves in the
picture, the bounds `o₀`, `o'`, `u'` for the map, the bounds `S` for the speeds of the vertices, and the bounds `κ` for the sides. -/
structure Checked (M : Mem) (w : Fin 3 → ℤ) (N : ℕ) (m : Fin 6 → Mo) (C : List KHold) (s o₀ o' u' : ℕ) (S : ℕ → ℕ) (κ : Tr → ℕ) (R : Rows) : Prop where
  view : ∀ i, |w i| ≤ 2 ^ 14
  N_pos : 0 < N
  N_le : N ≤ 2 ^ 42
  small : ∀ q, (m q).Small
  out : outline C = true
  rot₀ : ∑ q, dt (omC m q) (omC m q) ≤ (o₀ : ℤ) ^ 2
  rot' : (∑ q, ((m q).x.dq + (m q).y.dq + (m q).z.dq)) * 3 ≤ (o' : ℤ) ^ 2
  tra' : (∑ q, ((m q).u.dq + (m q).v.dq + (m q).w.dq)) * 3 ≤ (u' : ℤ) ^ 2
  speed : ∀ c : Fin 7, ∃ v : ℕ, ∑ q, dt (velC M w N m q c) (velC M w N m q c) ≤ (v : ℤ) ^ 2 ∧
    S c = v + (o' * 140000000 + o₀ * 2300000 + u' * 2 ^ 27) * 10050
  drift : ∀ c : Fin 7, S c * 1200 / (N * 9950) + 1608 ≤ s
  length : 9950 ^ 2 ≤ dt w w ∧ dt w w ≤ 10050 ^ 2
  slow : (o₀ + o') * (2400 * 2048) ≤ N
  left : ∀ r ∈ lefts C 0, ∀ t : Fin 3 → ℝ, (∀ i, |t i| ≤ 1) → (s * (s + 280000000) * (4 * 10050) + 1 : ℝ) ≤ val t (ori M w r)
  side : ∀ r ∈ moves C 0, ∃ v : ℕ, dt (crs w (cen M (fin7 r.b) - cen M (fin7 r.a))) (crs w (cen M (fin7 r.b) - cen M (fin7 r.a))) ≤ (v : ℤ) ^ 2 ∧
    κ r = (o₀ + o') * 803 * v + s * S r.c + ((o₀ + o') * 803 * 10050 * (s + 4600000) + 1)
  κ_le : ∀ r ∈ moves C 0, κ r ≤ 2 ^ 80
  means : Means M w N m κ (moves C 0) R

theorem cen_sub {M : Mem} {a b : ℕ} (ha : a < 7) (hb : b < 7) : z3 ((vx (vertsL M) b).c.sub (vx (vertsL M) a).c) = cen M (fin7 b) - cen M (fin7 a) := by
  have h1 := (vx_verts M (fin7 a)).1
  have h2 := (vx_verts M (fin7 b)).1
  rw [fin7_val ha] at h1
  rw [fin7_val hb] at h2
  rw [z3_sub, h1, h2]

theorem rootUp_sq {n : ℕ} {k : ℤ} (h : (n : ℤ) = k) : k ≤ (rootUp n : ℤ) ^ 2 := by rw [← h]; exact_mod_cast le_rootUp n

/-- **The test of a rule.** -/
theorem rule_spec {M : Mem} (hM : SmallM M) {H : List (List KHold)} {D : ℕ} {k : Rows → Bool} (h : rule bas H (vertsL M) D k = true) :
    ∃ w N m C s o₀ o' u' S κ R, k R = true ∧ Checked M w N m C s o₀ o' u' S κ R := by
  unfold rule at h
  have hp := bas_o
  generalize bas.o.p = p at h hp
  obtain ⟨E, -, h⟩ := fN_true h
  rw [fD3_eq] at h
  obtain ⟨N, hN, h⟩ := fN_true h
  obtain ⟨d, -, h⟩ := fN_true h
  obtain ⟨g, -, h⟩ := fN_true h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h⟩ := h
  obtain ⟨m, hm, h⟩ := mos_spec (Nat.mod_lt _ (by norm_num)) (Nat.le_of_ble_eq_true h1) h
  generalize hs : sizes _ = z at h
  obtain ⟨o, o', u'⟩ := z
  obtain ⟨s1, s2, s3⟩ := sizes_spec m hs
  obtain ⟨o₁, ho₁, h⟩ := fN_true h
  obtain ⟨o₀, ho₀, h⟩ := fN_true h
  obtain ⟨oo, hoo, h⟩ := fN_true h
  obtain ⟨u₁, hu₁, h⟩ := fN_true h
  obtain ⟨d', hd', h⟩ := fN_true h
  rw [fD3_eq, fD3_eq, fD3_eq, turns_eq] at h
  obtain ⟨S, h, hS⟩ := speeds_spec h
  obtain ⟨s, hs, h⟩ := fN_true h
  obtain ⟨x, hx, h⟩ := fN_true h
  generalize hW : (⟨⟨_, 16384⟩, ⟨_, 16384⟩, ⟨_, 16384⟩⟩ : D3) = W at h hS
  have hw : ∀ i, |z3 W i| ≤ 2 ^ 14 := fun i => by
    have : ∀ n : ℕ, |zz ⟨n.mod 32768, 16384⟩| ≤ 2 ^ 14 := fun n => by
      have := Nat.mod_lt n (show 0 < 32768 by norm_num)
      change |((n % 32768 : ℕ) : ℤ) - 16384| ≤ _
      rw [abs_le]; omega
    subst hW
    fin_cases i; exacts [this _, this _, this _]
  have hN1 : 0 < N ∧ N ≤ 2 ^ 42 := by
    rw [hN]
    refine ⟨Nat.two_pow_pos _, Nat.pow_le_pow_right (by norm_num) ?_⟩
    have := Nat.mod_lt (D.shiftRight 55) (show 0 < 16 by norm_num)
    change (D.shiftRight 55) % 16 + 27 ≤ 42
    omega
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, h⟩ := h
  have hout := c1
  replace c2 := Nat.le_of_ble_eq_true c2
  have hs' : s = largest S * 1200 / (N * 9950) + 1608 := hs
  have hoo' : oo = o₀ + o₁ := hoo
  obtain ⟨R', h, hκ, hR⟩ := sides_spec rfl hp (moves_ok hout) h
  obtain ⟨R, h, hM'⟩ := rows_spec hR h
  refine ⟨z3 W, N, m, _, s, o₀, o₁, u₁, fun i => nth 0 S i, _, R, h, hw, hN1.1, hN1.2, hm, hout, ?_, ?_, ?_, fun c => ?_, fun c => ?_, ?_, ?_, ?_, fun r hr => ?_, hκ, hM'⟩
  · rw [ho₀]; exact rootUp_sq s1
  · rw [ho₁]; exact rootUp_sq (by rw [← s2]; exact Nat.cast_mul _ _)
  · rw [hu₁]; exact rootUp_sq (by rw [← s3]; exact Nat.cast_mul _ _)
  · have e := hS c (by simp [vertsL])
    rw [zero_add, hd'] at e
    exact ⟨_, rootUp_sq (speed_spec rfl M N m c rfl rfl), e⟩
  · rw [hs']
    exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_right _ (le_largest S c))) _
  · rw [← z3_sq]
    exact ⟨by exact_mod_cast Nat.le_of_ble_eq_true c3, by exact_mod_cast Nat.le_of_ble_eq_true c4⟩
  · rw [← hoo']; exact Nat.le_of_ble_eq_true c5
  · intro r hr t ht
    have := leftsOK_spec rfl hM hw ?_ hp (lefts_ok hout) c6 r hr t ht
    · refine le_trans (le_of_eq ?_) this
      simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring
    · simp only [Nat.add_eq, Nat.mul_eq]
      calc _ ≤ 2 ^ 30 * (2 ^ 30 + 280000000) * (4 * 10050) + 1 := by gcongr
        _ ≤ _ := by norm_num
  · have hr' := moves_ok hout r hr
    refine ⟨_, rootUp_sq (n := (W.cross ((vx (vertsL M) r.b).c.sub (vx (vertsL M) r.a).c)).sq) ?_, ?_⟩
    · rw [z3_sq, z3_cross, cen_sub hr'.2.1 hr'.2.2]
    · rw [← hoo']
      have hx' : x = oo * 803 := hx
      rw [← hx']; rfl

end NearSept.Within
