module

public import Mathlib.Data.ZMod.Basic
public import SeptopertFamily.Cases
public import SeptopertFamily.Check

@[expose] public section

/-!
# The check is correct

`Rule.test_spec`: the test of the lanes says that each inner vertex lies to the left of each edge of the outline. `Rule.isRupert`: then the member is Rupert. `not_isNopert_of_check`: if
the check of all members succeeds, then no member with parameters within 12 of each other is a nopert.
-/

namespace SeptopertFamily

/-! ### Lanes -/

/-- The number with the integers of the list in its lanes. -/
def pack : List ℤ → ℤ
  | [] => 0
  | d :: l => d + 2 ^ 128 * pack l

theorem pack_bias : ∀ {l : List ℤ}, (∀ d ∈ l, |d| < 2 ^ 127) → 0 ≤ pack l + bias l.length ∧ pack l + bias l.length < 2 ^ (128 * l.length)
  | [], _ => by simp [pack, bias, lanes]
  | d :: l, h => by
    have h1 := pack_bias fun e he => h e (List.mem_cons_of_mem _ he)
    have h2 := abs_lt.1 (h d List.mem_cons_self)
    have e : pack (d :: l) + bias (d :: l).length = (d + (2 ^ 127 - 1)) + 2 ^ 128 * (pack l + bias l.length) := by
      simp only [pack, bias, List.length_cons, lanes, lane]; push_cast; ring
    rw [e, List.length_cons, show 128 * (l.length + 1) = 128 * l.length + 128 by ring, pow_add]
    constructor
    · nlinarith [h1.1]
    · nlinarith [h1.2]

/-- **The test of all lanes.** -/
theorem pos_of_tops : ∀ {l : List ℤ} {z : ℕ}, (∀ d ∈ l, |d| < 2 ^ 127) → (z : ℤ) = pack l + bias l.length → z &&& tops l.length = tops l.length →
    ∀ d ∈ l, 0 < d
  | [], _, _, _, _ => by simp
  | d :: l, z, h, hz, ht => by
    have h2 := abs_lt.1 (h d List.mem_cons_self)
    have e : (z : ℤ) = (d + (2 ^ 127 - 1)) + 2 ^ 128 * (pack l + bias l.length) := by
      rw [hz]; simp only [pack, bias, List.length_cons, lanes, lane]; push_cast; ring
    have em : ((z % 2 ^ 128 : ℕ) : ℤ) = d + (2 ^ 127 - 1) := by omega
    have ed : ((z / 2 ^ 128 : ℕ) : ℤ) = pack l + bias l.length := by omega
    have et : tops (d :: l).length = 2 ^ 127 + 2 ^ 128 * tops l.length := rfl
    have tm : tops (d :: l).length % 2 ^ 128 = 2 ^ 127 := by rw [et]; omega
    have td : tops (d :: l).length / 2 ^ 128 = tops l.length := by rw [et]; omega
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · have h3 := congrArg (· % 2 ^ 128) ht
      simp only [Nat.and_mod_two_pow, tm] at h3
      have h4 : 2 ^ 127 ≤ z % 2 ^ 128 := h3 ▸ Nat.and_le_left
      have h5 : ((2 ^ 127 : ℕ) : ℤ) ≤ ((z % 2 ^ 128 : ℕ) : ℤ) := by exact_mod_cast h4
      rw [em] at h5; push_cast at h5; linarith
    · have h3 := congrArg (· / 2 ^ 128) ht
      simp only [Nat.and_div_two_pow, td] at h3
      exact pos_of_tops (fun e he => h e (List.mem_cons_of_mem _ he)) ed h3 x hx

/-! ### The values of the forms -/

theorem size_pos : 0 < size := by unfold size; exact Nat.two_pow_pos _

theorem size_eq : (size : ℤ) = 2 ^ (128 * 42) := by unfold size lane; rw [Nat.cast_pow, Nat.cast_ofNat]

attribute [local irreducible] size

theorem residue_cast (z : ℤ) : ((residue z : ℕ) : ZMod size) = (z : ZMod size) := by
  have h : ((residue z : ℕ) : ℤ) = z % size := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast size_pos.ne'))
  rw [← Int.cast_natCast, h, ZMod.intCast_mod]

/-- The value of a linear form, modulo `size`. -/
noncomputable def Lin.at (u : Lin) (x : Fin 5 → ℤ) : ZMod size := u.a * x 0 + u.b * x 1 + u.c * x 2 + u.d * x 3
/-- The value of a quadratic form, modulo `size`. -/
noncomputable def Quad.at (q : Quad) (x : Fin 5 → ℤ) : ZMod size :=
  q.aa * x 0 ^ 2 + q.ab * (x 0 * x 1) + q.ac * (x 0 * x 2) + q.ad * (x 0 * x 3) + q.bb * x 1 ^ 2 + q.bc * (x 1 * x 2) + q.bd * (x 1 * x 3) +
    q.cc * x 2 ^ 2 + q.cd * (x 2 * x 3) + q.dd * x 3 ^ 2

variable {x : Fin 5 → ℤ}

theorem Lin.at_add (u v : Lin) : (add u v).at x = u.at x + v.at x := by simp only [Lin.at, add, Nat.add_eq]; push_cast; ring
theorem Lin.at_smul (k : ℕ) (u : Lin) : (smul k u).at x = k * u.at x := by simp only [Lin.at, smul, Nat.mul_eq]; push_cast; ring
theorem Lin.at_sub (u v : Lin) : (sub u v).at x = u.at x - v.at x := by rw [sub, at_add, at_smul, residue_cast]; push_cast; ring
theorem Lin.at_mul (u v : Lin) : (mul u v).at x = u.at x * v.at x := by simp only [Lin.at, mul, Quad.at, Nat.add_eq, Nat.mul_eq]; push_cast; ring
theorem Quad.at_zero : zero.at x = 0 := by simp [Quad.at, zero]
theorem Quad.at_add (u v : Quad) : (add u v).at x = u.at x + v.at x := by simp only [Quad.at, add, Nat.add_eq]; push_cast; ring
theorem Quad.at_smul (k : ℕ) (u : Quad) : (smul k u).at x = k * u.at x := by simp only [Quad.at, smul, Nat.mul_eq]; push_cast; ring
theorem Quad.at_sub (u v : Quad) : (sub u v).at x = u.at x - v.at x := by rw [sub, at_add, at_smul, residue_cast]; push_cast; ring

/-- The product of a row with an integer point. -/
def dot (m : ℤ × ℤ × ℤ) (v : Fin 3 → ℤ) : ℤ := m.1 * v 0 + m.2.1 * v 1 + m.2.2 * v 2

/-- The value of a translation. -/
def Shift.at (t : Shift) (x : Fin 5 → ℤ) : ℤ := t.a * x 0 + t.b * x 1 + t.c * x 2 + t.d * x 3

theorem Lin.at_ofShift (t : Shift) : (ofShift t).at x = t.at x := by simp only [Lin.at, ofShift, residue_cast, Shift.at]; push_cast; ring

theorem Lin.at_vertex (hx : x 4 = 0) (m : ℤ × ℤ × ℤ) (k : Fin 7) : (vertex m k).at x = dot m (vtx x k) := by
  fin_cases k <;> simp [Lin.at, vertex, dot, vtx, hx, residue_cast] <;> ring

namespace Rule

variable (r : Rule)

/-- How far the inner vertex `k` lies to the left of the way from the outer vertex `i` to `j`, times the denominators. -/
def left (x : Fin 5 → ℤ) (e : Fin 7 × Fin 7) (k : Fin 7) : ℤ :=
  let X (i : Fin 7) := dot r.outer.row0 (vtx x i)
  let Y (i : Fin 7) := dot r.outer.row1 (vtx x i)
  (Y e.1 - Y e.2) * (r.outer.norm * (2 ^ 20 * dot r.inner.row0 (vtx x k) + r.inner.norm * r.tx.at x)) +
    (X e.2 - X e.1) * (r.outer.norm * (2 ^ 20 * dot r.inner.row1 (vtx x k) + r.inner.norm * r.ty.at x)) +
    2 ^ 20 * r.inner.norm * (X e.1 * Y e.2 - X e.2 * Y e.1)

/-- The numbers for one edge. -/
def lefts (x : Fin 5 → ℤ) (e : Fin 7 × Fin 7) : List ℤ := [r.left x e 0, r.left x e 1, r.left x e 2, r.left x e 3, r.left x e 4, r.left x e 5, r.left x e 6]

theorem mem_lefts (e : Fin 7 × Fin 7) (k : Fin 7) : r.left x e k ∈ r.lefts x e := by fin_cases k <;> simp [lefts]

theorem at_form (hx : x 4 = 0) : ∀ l : List (Fin 7 × Fin 7), (r.form (.pack7 r.ix) (.pack7 r.iy) l).at x = (pack (l.flatMap (r.lefts x)) : ℤ)
  | [] => by simp [form, Quad.at_zero, pack]
  | e :: l => by
    rw [form, Quad.at_add, Quad.at_smul, at_form hx l, List.flatMap_cons]
    simp only [-Nat.reducePow, -Int.reducePow, edge, ox, oy, ix, iy, Lin.pack7, Quad.at_add, Quad.at_sub, Quad.at_smul, Lin.at_mul, Lin.at_add, Lin.at_sub, Lin.at_smul, Lin.at_vertex hx, Lin.at_ofShift,
      residue_cast, lefts, List.cons_append, List.nil_append, pack, left, pow_mul (2 : ℕ) lane 7]
    push_cast [-Nat.reducePow, -Int.reducePow]
    rw [residue_cast, show (2 : ZMod size) ^ 128 = 2 ^ lane from rfl]
    generalize (2 : ZMod size) ^ lane = B
    ring

/-! ### The numbers fit into the lanes -/

theorem abs_dot_le {m : ℤ × ℤ × ℤ} {v : Fin 3 → ℤ} {N : ℤ} (h0 : |m.1| ≤ N) (h1 : |m.2.1| ≤ N) (h2 : |m.2.2| ≤ N) (hv : ∀ c, |v c| ≤ 12) : |dot m v| ≤ 36 * N := by
  have hN : 0 ≤ N := (abs_nonneg _).trans h0
  have e : ∀ {a : ℤ} (c : Fin 3), |a| ≤ N → |a * v c| ≤ N * 12 := fun c ha => by rw [abs_mul]; exact mul_le_mul ha (hv c) (abs_nonneg _) hN
  have := abs_add_three (m.1 * v 0) (m.2.1 * v 1) (m.2.2 * v 2)
  have := e 0 h0; have := e 1 h1; have := e 2 h2
  unfold dot; linarith

theorem _root_.SeptopertFamily.Quat.row_le (q : Quat) :
    (|q.row0.1| ≤ q.norm ∧ |q.row0.2.1| ≤ q.norm ∧ |q.row0.2.2| ≤ q.norm) ∧ |q.row1.1| ≤ q.norm ∧ |q.row1.2.1| ≤ q.norm ∧ |q.row1.2.2| ≤ q.norm := by
  obtain ⟨w, x, y, z⟩ := q
  simp only [Quat.row0, Quat.row1, Quat.norm, abs_le]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (x + y), sq_nonneg (x - y), sq_nonneg (w + z), sq_nonneg (w - z), sq_nonneg (x + z), sq_nonneg (x - z), sq_nonneg (w + y),
      sq_nonneg (w - y), sq_nonneg (y + z), sq_nonneg (y - z), sq_nonneg (w + x), sq_nonneg (w - x), sq_nonneg w, sq_nonneg x, sq_nonneg y, sq_nonneg z]

/-- What `ok` says. -/
structure Ok : Prop where
  ne : r.outline ≠ []
  length : r.edges.length ≤ 6
  outer_pos : 0 < r.outer.norm
  inner_pos : 0 < r.inner.norm
  outer_le : r.outer.norm ≤ 2 ^ 24
  inner_le : r.inner.norm ≤ 2 ^ 24
  tx : ∀ t ∈ [r.tx.a, r.tx.b, r.tx.c, r.tx.d], |t| ≤ 2 ^ 30
  ty : ∀ t ∈ [r.ty.a, r.ty.b, r.ty.c, r.ty.d], |t| ≤ 2 ^ 30

variable {r}

theorem ok_spec (h : r.ok = true) : r.Ok := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have h8 : ∀ t ∈ [r.tx.a, r.tx.b, r.tx.c, r.tx.d, r.ty.a, r.ty.b, r.ty.c, r.ty.d], |t| ≤ 2 ^ 30 := fun t ht => by
    have := h7 t ht
    rw [Int.abs_eq_natAbs]; exact_mod_cast this
  exact ⟨h1, h2, h3, h4, h5, h6, fun t ht => h8 t (by simp at ht ⊢; tauto), fun t ht => h8 t (by simp at ht ⊢; tauto)⟩

theorem _root_.SeptopertFamily.Shift.abs_at_le {u : Shift} {N : ℤ} (h : ∀ t ∈ [u.a, u.b, u.c, u.d], |t| ≤ N) (hx : ∀ i, |x i| ≤ 12) : |u.at x| ≤ 48 * N := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hN : 0 ≤ N := (abs_nonneg _).trans h0
  have e : ∀ {a : ℤ} (c : Fin 5), |a| ≤ N → |a * x c| ≤ N * 12 := fun c ha => by rw [abs_mul]; exact mul_le_mul ha (hx c) (abs_nonneg _) hN
  have := abs_add_three (u.a * x 0 + u.b * x 1) (u.c * x 2) (u.d * x 3)
  have := abs_add_le (u.a * x 0) (u.b * x 1)
  have := e 0 h0; have := e 1 h1; have := e 2 h2; have := e 3 h3
  unfold Shift.at; linarith

theorem abs_vtx_le (hx : ∀ i, |x i| ≤ 12) (k : Fin 7) (c : Fin 3) : |vtx x k c| ≤ 12 := by
  fin_cases k <;> fin_cases c <;> exact hx _

theorem abs_mul_le' {a b A B : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem abs_left_lt (h : r.Ok) (hx : ∀ i, |x i| ≤ 12) (e : Fin 7 × Fin 7) (k : Fin 7) : |r.left x e k| < 2 ^ 127 := by
  have hv := abs_vtx_le hx
  obtain ⟨⟨a1, a2, a3⟩, a4, a5, a6⟩ := r.outer.row_le
  obtain ⟨⟨b1, b2, b3⟩, b4, b5, b6⟩ := r.inner.row_le
  have ox : ∀ i, |dot r.outer.row0 (vtx x i)| ≤ 2 ^ 30 := fun i => (abs_dot_le a1 a2 a3 (hv i)).trans (by linarith [h.outer_le])
  have oy : ∀ i, |dot r.outer.row1 (vtx x i)| ≤ 2 ^ 30 := fun i => (abs_dot_le a4 a5 a6 (hv i)).trans (by linarith [h.outer_le])
  have hn : |r.outer.norm| ≤ 2 ^ 24 := by rw [abs_of_pos h.outer_pos]; exact h.outer_le
  have hm : |r.inner.norm| ≤ 2 ^ 24 := by rw [abs_of_pos h.inner_pos]; exact h.inner_le
  have inner : ∀ {m : ℤ × ℤ × ℤ} {t : Shift}, |m.1| ≤ r.inner.norm → |m.2.1| ≤ r.inner.norm → |m.2.2| ≤ r.inner.norm → (∀ s ∈ [t.a, t.b, t.c, t.d], |s| ≤ 2 ^ 30) →
      |r.outer.norm * (2 ^ 20 * dot m (vtx x k) + r.inner.norm * t.at x)| ≤ 2 ^ 85 := by
    intro m t c1 c2 c3 ht
    have h1 : |dot m (vtx x k)| ≤ 36 * 2 ^ 24 := (abs_dot_le c1 c2 c3 (hv k)).trans (by linarith [h.inner_le])
    have h2 := abs_mul_le' hm (Shift.abs_at_le ht hx)
    have h3 := abs_mul_le' (a := 2 ^ 20) (A := 2 ^ 20) (by norm_num) h1
    exact (abs_mul_le' hn ((abs_add_le _ _).trans (add_le_add h3 h2))).trans (by norm_num)
  have ix := inner b1 b2 b3 h.tx
  have iy := inner b4 b5 b6 h.ty
  have sub : ∀ {a b : ℤ}, |a| ≤ 2 ^ 30 → |b| ≤ 2 ^ 30 → |a - b| ≤ 2 ^ 31 := fun ha hb => (abs_sub _ _).trans (by linarith)
  have t1 := abs_mul_le' (sub (oy e.1) (oy e.2)) ix
  have t2 := abs_mul_le' (sub (ox e.2) (ox e.1)) iy
  have t3 := abs_mul_le' (abs_mul_le' (a := 2 ^ 20) (A := 2 ^ 20) (by norm_num) hm)
    ((abs_sub _ _).trans (add_le_add (abs_mul_le' (ox e.1) (oy e.2)) (abs_mul_le' (ox e.2) (oy e.1))))
  refine (abs_add_three _ _ _).trans_lt (lt_of_le_of_lt (add_le_add (add_le_add t1 t2) t3) (by norm_num))

end Rule

/-! ### The test for one member -/

theorem scaled_cast (k : ℤ) (x : ℕ) : ((scaled k x : ℕ) : ZMod size) = k * x := by
  show (((residue k * x) % size : ℕ) : ZMod size) = k * x
  rw [ZMod.natCast_mod, Nat.cast_mul, residue_cast]

theorem Quad.value_cast (q : Quad) (a b c d : ℕ) :
    ((q.coeffs.value a b c d : ℕ) : ZMod size) = q.at ![a - 12, b - 12, c - 12, d - 12, 0] := by
  simp only [Coeffs.value, Nat.add_eq, Nat.mul_eq, coeffs]
  push_cast
  simp only [scaled_cast]
  simp only [Quad.at, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

theorem length_lefts (r : Rule) (l : List (Fin 7 × Fin 7)) : (l.flatMap (r.lefts x)).length = 7 * l.length := by
  induction l with
  | nil => rfl
  | cons e l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons, mul_add, add_comm]; rfl

/-- **What the test of a rule says**: each inner vertex lies to the left of each edge. -/
theorem Rule.test_spec {r : Rule} {a b c d : ℕ} (h : r.test a b c d = true) (ha : a ≤ 24) (hb : b ≤ 24) (hc : c ≤ 24) (hd : d ≤ 24) :
    r.Ok ∧ ∀ e ∈ r.edges, ∀ k, 0 < r.left ![a - 12, b - 12, c - 12, d - 12, 0] e k := by
  rw [test, Bool.and_eq_true] at h
  have ok := ok_spec h.1
  refine ⟨ok, fun e he k => ?_⟩
  set x : Fin 5 → ℤ := ![a - 12, b - 12, c - 12, d - 12, 0] with hx
  have hx1 : ∀ i, |x i| ≤ 12 := fun i => by rw [abs_le]; fin_cases i <;> simp [hx] <;> omega
  have hl : ∀ d ∈ r.edges.flatMap (r.lefts x), |d| < 2 ^ 127 := fun d hd => by
    obtain ⟨e, -, he⟩ := List.mem_flatMap.1 hd
    simp only [lefts, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact abs_left_lt ok hx1 _ _
  have h1 := Nat.eq_of_beq_eq_true h.2
  rw [← length_lefts (x := x)] at h1
  refine pos_of_tops hl ?_ h1 _ (List.mem_flatMap.2 ⟨e, he, r.mem_lefts e k⟩)
  have hr := pack_bias hl
  have hs : (2 : ℤ) ^ (128 * (r.edges.flatMap (r.lefts x)).length) ≤ size := by
    rw [length_lefts, size_eq]
    exact pow_le_pow_right₀ (by norm_num) (by have := ok.length; omega)
  have h2 : ((((r.form (.pack7 r.ix) (.pack7 r.iy) r.edges).coeffs.value a b c d + bias (r.edges.flatMap (r.lefts x)).length : ℕ) : ℤ) : ZMod size) =
      ((pack (r.edges.flatMap (r.lefts x)) + bias (r.edges.flatMap (r.lefts x)).length : ℤ) : ZMod size) := by
    push_cast; rw [Quad.value_cast, at_form _ rfl]
  rw [ZMod.intCast_eq_intCast_iff'] at h2
  show ((_ % size : ℕ) : ℤ) = _
  rw [Int.natCast_emod, Nat.add_eq, h2]
  exact Int.emod_eq_of_lt hr.1 (hr.2.trans_le hs)

/-! ### Passages -/

/-- The entries of the quaternion. -/
def Quat.vec (q : Quat) : Fin 4 → ℝ := ![q.w, q.x, q.y, q.z]

theorem Quat.norm_vec (q : Quat) : quatNorm q.vec = q.norm := by simp [quatNorm, Quat.vec, Quat.norm]

theorem Quat.shadow (q : Quat) (v : Fin 3 → ℤ) :
    proj_xy ((quatRot q.vec).toEuclideanLin (toR3 v)) = !₂[(dot q.row0 v : ℝ) / q.norm, (dot q.row1 v : ℝ) / q.norm] := by
  rw [quatRot, Quat.norm_vec]
  ext c
  fin_cases c <;>
    simp [proj_xy, Matrix.toLpLin_apply, quatMat, dotProduct, Fin.sum_univ_three, dot, Quat.vec, Quat.row0, Quat.row1] <;> ring

theorem mem_edges {f : Fin 7} : ∀ {l : List (Fin 7)} {i}, i ∈ l → ∃ j, (j ∈ l ∨ j = f) ∧ (i, j) ∈ edges f l
  | [k], i, h => ⟨f, .inr rfl, by simpa [edges] using h⟩
  | k :: j :: l, i, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨j, by simp, by simp [edges]⟩
    · obtain ⟨j', h1, h2⟩ := mem_edges h
      exact ⟨j', h1.imp_left (List.mem_cons_of_mem _), List.mem_cons_of_mem _ h2⟩

/-- **The passage.** -/
theorem Rule.isRupert {r : Rule} (ok : r.Ok) (h : ∀ e ∈ r.edges, ∀ k, 0 < r.left x e k) : IsRupert (familyVerts x) := by
  have hNo : (0 : ℝ) < r.outer.norm := by exact_mod_cast ok.outer_pos
  have hNi : (0 : ℝ) < r.inner.norm := by exact_mod_cast ok.inner_pos
  rw [familyVerts_eq]
  refine isRupert_of_forall_mem_interior _ (quatRot_mem_SO3 r.inner.vec (by rw [Quat.norm_vec]; exact hNi.ne'))
    (quatRot_mem_SO3 r.outer.vec (by rw [Quat.norm_vec]; exact hNo.ne')) !₂[(r.tx.at x : ℝ) / 2 ^ 20, (r.ty.at x : ℝ) / 2 ^ 20] fun v hv => ?_
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
  have hnext : ∀ i : {i // i ∈ r.outline}, ∃ j : {i // i ∈ r.outline}, (i.1, j.1) ∈ r.edges := fun ⟨i, hi⟩ => by
    obtain ⟨j, h1, h2⟩ := mem_edges (f := r.outline.headD 0) hi
    refine ⟨⟨j, h1.elim id ?_⟩, h2⟩
    rintro rfl
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil ok.ne
    simp [hl]
  choose next hn using hnext
  have : Nonempty {i // i ∈ r.outline} := let ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ ok.ne; ⟨⟨i, hi⟩⟩
  refine interior_mono (convexHull_mono ?_) (mem_interior_convexHull_of_next
    (fun i : {i // i ∈ r.outline} => proj_xy ((quatRot r.outer.vec).toEuclideanLin (toR3 (vtx x i)))) next _ fun i => ?_)
  · rintro _ ⟨i, rfl⟩
    exact ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i.1)), rfl⟩
  · have h1 : (0 : ℝ) < r.left x (i, next i) k := by exact_mod_cast h _ (hn i) k
    simp only [left] at h1
    push_cast at h1
    simp only [Quat.shadow]
    have e : cross2 (!₂[(dot r.outer.row0 (vtx x i) : ℝ) / r.outer.norm, (dot r.outer.row1 (vtx x i) : ℝ) / r.outer.norm] -
          (!₂[(r.tx.at x : ℝ) / 2 ^ 20, (r.ty.at x : ℝ) / 2 ^ 20] + !₂[(dot r.inner.row0 (vtx x k) : ℝ) / r.inner.norm, (dot r.inner.row1 (vtx x k) : ℝ) / r.inner.norm]))
        (!₂[(dot r.outer.row0 (vtx x (next i)) : ℝ) / r.outer.norm, (dot r.outer.row1 (vtx x (next i)) : ℝ) / r.outer.norm] -
          (!₂[(r.tx.at x : ℝ) / 2 ^ 20, (r.ty.at x : ℝ) / 2 ^ 20] + !₂[(dot r.inner.row0 (vtx x k) : ℝ) / r.inner.norm, (dot r.inner.row1 (vtx x k) : ℝ) / r.inner.norm])) =
        (2 ^ 20 * r.inner.norm * r.outer.norm ^ 2 : ℝ)⁻¹ * (((dot r.outer.row1 (vtx x i) : ℝ) - dot r.outer.row1 (vtx x (next i))) *
          (r.outer.norm * (2 ^ 20 * dot r.inner.row0 (vtx x k) + r.inner.norm * r.tx.at x)) +
          ((dot r.outer.row0 (vtx x (next i)) : ℝ) - dot r.outer.row0 (vtx x i)) * (r.outer.norm * (2 ^ 20 * dot r.inner.row1 (vtx x k) + r.inner.norm * r.ty.at x)) +
          2 ^ 20 * r.inner.norm * ((dot r.outer.row0 (vtx x i) : ℝ) * dot r.outer.row1 (vtx x (next i)) - dot r.outer.row0 (vtx x (next i)) * dot r.outer.row1 (vtx x i))) := by
      simp [cross2]; field_simp; ring
    rw [e]
    exact mul_pos (by positivity) (by linarith)

/-! ### All members -/

/-- The member with the parameters `a - 12`, `b - 12`, `c - 12`, `d - 12`, 0. -/
def tuple (a b c d : ℕ) : Fin 5 → ℤ := ![a - 12, b - 12, c - 12, d - 12, 0]

/-- What `hull1` says. The parameters may have any common shift. -/
theorem not_isNopert_of_hull1 {C D a b c d : ℕ} (hC : (C : ℤ) = x 0 + 2 * x 1 - 3 * x 4) (hD : (D : ℤ) = x 2 + 2 * x 3 - 3 * x 4) (h0 : 0 < D) (hCD : C ≤ D)
    (e₁ : x 0 - x 1 = a - b) (e₂ : x 2 - x 3 = c - d) (h : hull1 C D a b c d = true) : ¬ IsNopert (familyVerts x) := by
  simp only [hull1, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  have h0' : (0 : ℤ) < D := by exact_mod_cast h0
  have hCD' : (C : ℤ) ≤ D := by exact_mod_cast hCD
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ <;> zify at h1 h2 h3
  · exact not_isNopert_of_vertex 1 hC hD h0' hCD' (by rw [e₂]; linarith) (by rw [e₁, e₂]; linarith) (by rw [e₁, e₂]; linarith)
  · exact not_isNopert_of_vertex (-1) hC hD h0' hCD' (by rw [e₂]; linarith) (by rw [e₁, e₂]; linarith) (by rw [e₁, e₂]; linarith)

theorem member_spec {rules : List Rule} {code a b c d : ℕ} (h : member rules code a b c d = true) (ha : a ≤ 24) (hb : b ≤ 24) (hc : c ≤ 24) (hd : d ≤ 24)
    (h1 : 36 < a + 2 * b) (h2 : a + 2 * b ≤ c + 2 * d) : ¬ IsNopert (familyVerts (tuple a b c d)) := by
  unfold member at h
  split at h
  · have hC : ((a + 2 * b - 36 : ℕ) : ℤ) = tuple a b c d 0 + 2 * tuple a b c d 1 - 3 * tuple a b c d 4 := by
      rw [Nat.cast_sub h1.le]; simp [tuple]; ring
    have hD : ((c + 2 * d - 36 : ℕ) : ℤ) = tuple a b c d 2 + 2 * tuple a b c d 3 - 3 * tuple a b c d 4 := by
      rw [Nat.cast_sub (h1.le.trans h2)]; simp [tuple]; ring
    simp only [hull, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.sub_eq] at h
    rcases h with ((h | h) | h) | ⟨h3, h⟩
    · exact not_isNopert_of_eq (by simp [tuple, h])
    · rw [← familyVerts_swap]
      exact not_isNopert_of_eq (by simp [tuple, h])
    · exact not_isNopert_of_hull1 hC hD (by omega) (by omega) (by simp [tuple]) (by simp [tuple]) h
    · rw [← familyVerts_swap]
      exact not_isNopert_of_hull1 hD hC (by omega) h3.ge (by simp [tuple]) (by simp [tuple]) h
  · split at h
    · simp at h
    · obtain ⟨ok, h3⟩ := Rule.test_spec h ha hb hc hd
      exact fun hN => hN.2 (Rule.isRupert ok h3)

theorem allD_spec {rules : List Rule} {a b c : ℕ} : ∀ {n d₀ w : ℕ}, allD rules a b c n d₀ w = true → ∀ d, d₀ ≤ d → d < d₀ + n → ∃ code, member rules code a b c d = true
  | 0, _, _, _, _, _, _ => by omega
  | n + 1, d₀, w, h, d, h1, h2 => by
    rw [allD, Bool.and_eq_true] at h
    rcases h1.eq_or_lt with rfl | h1
    · exact ⟨_, h.1⟩
    · exact allD_spec h.2 d h1 (by rw [Nat.succ_eq_add_one]; omega)

theorem allC_spec {rules : List Rule} {a b : ℕ} (h0 : 24 ≤ a + 2 * b) : ∀ {l : List ℕ} {c₀ : ℕ}, allC rules a b c₀ l = true → ∀ c d, c₀ ≤ c → c ≤ a + 12 → c ≤ b + 12 → c ≤ 24 →
    a ≤ d + 12 → b ≤ d + 12 → c ≤ d + 12 → d ≤ a + 12 → d ≤ b + 12 → d ≤ c + 12 → d ≤ 24 → a + 2 * b ≤ c + 2 * d → (c < a → a + 2 * b < c + 2 * d) →
    ∃ code, member rules code a b c d = true
  | [], c₀, h, c, d => by rw [allC, Nat.blt_eq] at h; omega
  | w :: l, c₀, h, c, d => by
    rw [allC, Bool.and_eq_true] at h
    intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    rcases h1.eq_or_lt with rfl | h1
    · refine allD_spec h.1 d ?_ ?_ <;> cases hb : Nat.blt c₀ a <;> simp only [Bool.cond_true, Bool.cond_false]
      · omega
      · have := h13 (Nat.blt_eq ▸ hb); omega
      · omega
      · have := h13 (Nat.blt_eq ▸ hb); omega
    · exact allC_spec h0 h.2 c d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13

theorem allB_spec {rules : List Rule} {a : ℕ} : ∀ {l : List (List ℕ)} {b₀ : ℕ}, allB rules a b₀ l = true → ∀ b, b₀ ≤ b → b ≤ a + 12 → b ≤ 24 →
    ∃ l', allC rules a b (max a b - 12) l' = true
  | [], b₀, h, b => by rw [allB, Nat.blt_eq] at h; omega
  | l :: ls, b₀, h, b => by
    rw [allB, Bool.and_eq_true] at h
    intro h1 h2 h3
    rcases h1.eq_or_lt with rfl | h1
    · exact ⟨_, h.1⟩
    · exact allB_spec h.2 b h1 h2 h3

theorem allA_spec {rules : List Rule} : ∀ {l : List (List (List ℕ))} {a₀ : ℕ}, allA rules a₀ l = true → ∀ a, a₀ ≤ a → a ≤ 24 →
    ∃ l', allB rules a (max (a - 12) ((38 - a) / 2)) l' = true
  | [], a₀, h, a => by rw [allA, Nat.blt_eq] at h; omega
  | l :: ls, a₀, h, a => by
    rw [allA, Bool.and_eq_true] at h
    intro h1 h2
    rcases h1.eq_or_lt with rfl | h1
    · exact ⟨_, h.1⟩
    · exact allA_spec h.2 a h1 h2

/-- The members with both triangles above the apex, the first one not above the second. -/
theorem not_isNopert_of_allA {rules : List Rule} {l : List (List (List ℕ))} (h : allA rules 0 l = true) (h4 : x 4 = 0) (hx : ∀ i j, x i - x j ≤ 12)
    (h1 : 0 < x 0 + 2 * x 1) (h2 : x 0 + 2 * x 1 ≤ x 2 + 2 * x 3) (h3 : x 2 < x 0 → x 0 + 2 * x 1 < x 2 + 2 * x 3) : ¬ IsNopert (familyVerts x) := by
  have up : ∀ i, x i ≤ 12 := fun i => by have := hx i 4; omega
  have low : ∀ i, -12 ≤ x i := fun i => by have := hx 4 i; omega
  have ex : ∀ i, ∃ a : ℕ, (a : ℤ) = x i + 12 := fun i => ⟨(x i + 12).toNat, Int.toNat_of_nonneg (by linarith [low i])⟩
  obtain ⟨a, ha⟩ := ex 0
  obtain ⟨b, hb⟩ := ex 1
  obtain ⟨c, hc⟩ := ex 2
  obtain ⟨d, hd⟩ := ex 3
  have e : x = tuple a b c d := by
    funext i; fin_cases i <;> simp [tuple, ha, hb, hc, hd, h4]
  have := up 0; have := up 1; have := up 2; have := up 3
  have := hx 0 1; have := hx 0 2; have := hx 0 3; have := hx 1 0; have := hx 1 2; have := hx 1 3
  have := hx 2 0; have := hx 2 1; have := hx 2 3; have := hx 3 0; have := hx 3 1; have := hx 3 2
  obtain ⟨l₁, hl₁⟩ := allA_spec h a (Nat.zero_le _) (by omega)
  obtain ⟨l₂, hl₂⟩ := allB_spec hl₁ b (by omega) (by omega) (by omega)
  obtain ⟨code, hm⟩ := allC_spec (by omega) hl₂ c d (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  rw [e]
  exact member_spec hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- **The check of all members.** -/
theorem not_isNopert_of_check {rules : List Rule} {l : List (List (List ℕ))} (h : allA rules 0 l = true) (x : Fin 5 → ℤ) (hx : ∀ i j, x i - x j ≤ 12) :
    ¬ IsNopert (familyVerts x) := by
  -- both triangles above the apex
  have above : ∀ y : Fin 5 → ℤ, y 4 = 0 → (∀ i j, y i - y j ≤ 12) → 0 < y 0 + 2 * y 1 → 0 < y 2 + 2 * y 3 → ¬ IsNopert (familyVerts y) := by
    intro y h4 hy h1 h2
    by_cases h3 : y 0 + 2 * y 1 < y 2 + 2 * y 3 ∨ (y 0 + 2 * y 1 = y 2 + 2 * y 3 ∧ y 0 ≤ y 2)
    · exact not_isNopert_of_allA h h4 hy h1 (by omega) (by omega)
    · rw [← familyVerts_swap]
      refine not_isNopert_of_allA h h4 (fun i j => ?_) h2 ?_ ?_
      · fin_cases i <;> fin_cases j <;> exact hy _ _
      · show y 2 + 2 * y 3 ≤ y 0 + 2 * y 1; omega
      · show y 0 < y 2 → y 2 + 2 * y 3 < y 0 + 2 * y 1; omega
  -- the apex is 0
  have apex : ∀ y : Fin 5 → ℤ, y 4 = 0 → (∀ i j, y i - y j ≤ 12) → ¬ IsNopert (familyVerts y) := by
    intro y h4 hy
    rcases lt_or_ge 0 (y 0 + 2 * y 1) with h1 | h1 <;> rcases lt_or_ge 0 (y 2 + 2 * y 3) with h2 | h2
    · exact above y h4 hy h1 h2
    · rw [← familyVerts_swap]
      exact not_isNopert_of_apex (by show y 2 + 2 * y 3 - 3 * y 4 ≤ 0; omega) (by show 0 ≤ y 0 + 2 * y 1 - 3 * y 4; omega)
    · exact not_isNopert_of_apex (by omega) (by omega)
    · rcases h1.eq_or_lt with h1 | h1
      · rw [← familyVerts_swap]
        exact not_isNopert_of_apex (by show y 2 + 2 * y 3 - 3 * y 4 ≤ 0; omega) (by show 0 ≤ y 0 + 2 * y 1 - 3 * y 4; omega)
      rcases h2.eq_or_lt with h2 | h2
      · exact not_isNopert_of_apex (by omega) (by omega)
      have := not_isNopert_affine (above (fun i => 0 + -1 * y i) (by simp [h4]) (fun i j => by linarith [hy j i]) (by omega) (by omega)) 0 (-1) (by norm_num)
      simpa using this
  have := not_isNopert_affine (apex (fun i => x i - x 4) (sub_self _) fun i j => by linarith [hx i j]) (x 4) 1 one_ne_zero
  simpa using this

end SeptopertFamily

end
