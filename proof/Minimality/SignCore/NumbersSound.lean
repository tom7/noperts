module

public import Minimality.SignCore.Numbers

@[expose] public section

/-!
# Sign cores (3): the names are sound

For every solid with the given faces, all names that `dotNames`, `detNames` and `wedgeNames` list for a number are names of that number.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.SignCore

theorem inner_coords (a b : ℝ³) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

theorem ext_coords {a b : ℝ³} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  ext i; fin_cases i <;> assumption

/-! ### Signs -/

theorem sign_eq_of_mul_pos {a b : ℝ} (h : 0 < a * b) : SignType.sign a = SignType.sign b := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [sign_pos ha, sign_pos hb]
  · rw [sign_neg ha, sign_neg hb]

/-- If `a p = b q` with `p > 0`, then `a` has the sign of `b q`. -/
theorem sign_of_mul_eq {a p b q : ℝ} (hp : 0 < p) (h : a * p = b * q) : SignType.sign a = SignType.sign b * SignType.sign q := by
  rw [← sign_mul, ← h, sign_mul, sign_pos hp, mul_one]

theorem known_iff {s : SignType} : known s = true ↔ s ≠ 0 := by cases s <;> decide

theorem sign_mul_self_of_ne {s : SignType} (h : s ≠ 0) : s * s = 1 := by revert h; cases s <;> decide

theorem minus_sound {a b : ℝ} {s : SignType} (h : minus (SignType.sign a) (SignType.sign b) = some s) : SignType.sign (a - b) = s := by
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb <;>
    simp only [ha, hb, sign_neg, sign_pos, sign_zero, sub_zero, zero_sub, Left.sign_neg] at h ⊢ <;>
    first
    | (simp [minus] at h; done)
    | (have h : some _ = some s := h
       obtain rfl := Option.some.inj h
       first | rfl | exact sign_neg (by linarith) | exact sign_pos (by linarith))

theorem first_some {α : Type} {f : ℕ → Option α} {a : α} : ∀ {n : ℕ}, first f n = some a → ∃ t < n, f t = some a
  | 0, h => by simp [first] at h
  | n + 1, h => by
    rw [first_succ] at h
    cases hf : f n with
    | some b => rw [hf] at h; exact ⟨n, n.lt_succ_self, hf.trans h⟩
    | none => rw [hf] at h; obtain ⟨t, ht, h⟩ := first_some h; exact ⟨t, ht.trans n.lt_succ_self, h⟩

theorem cond_some {α : Type} {c : Bool} {o : Option α} {a : α} (h : (bif c then o else none) = some a) : c = true ∧ o = some a := by
  cases c <;> simp_all

/-! ### Names -/

/-- All names in the list are names of the number. -/
def AllNamed (v : ℕ → ℝ³) (r : ℝ) (ns : List Name) : Prop := ∀ n ∈ ns, Named v r n

theorem named_one {v : ℕ → ℝ³} {r : ℝ} {s : SignType} (h : SignType.sign r = s) : Named v r (s, .one) := by
  rw [Named, Key.val, sign_one, mul_one, h]

theorem allNamed_one {v : ℕ → ℝ³} {r : ℝ} {s : SignType} (h : SignType.sign r = s) : AllNamed v r [(s, .one)] := by
  simpa [AllNamed] using named_one h

theorem allNamed_scale {v : ℕ → ℝ³} {r q : ℝ} {s : SignType} {ns : List Name} (h : SignType.sign r = s * SignType.sign q) (hn : AllNamed v q ns) :
    AllNamed v r (scale s ns) := by
  intro n hm
  obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hm
  rw [Named, h, hn m hm', mul_assoc]

theorem named_det (v : ℕ → ℝ³) (s : SignType) (a b c : ℕ) {r : ℝ} (h : SignType.sign r = s * SignType.sign (det3 (v a) (v b) (v c))) :
    Named v r (detName s a b c) := by
  unfold detName
  cases Nat.blt a b
  · have : det3 (v a) (v b) (v c) = -det3 (v b) (v a) (v c) := by simp only [det3_expand]; ring
    rw [this, Left.sign_neg, mul_neg, ← neg_mul] at h
    exact h
  · exact h

/-! ### Points -/

theorem Face.has_iff {f : Face} {p : ℕ} : f.has p = true ↔ f.mask.testBit p = true := by
  have : f.has p = Nat.beq (f.mask >>> p &&& 1) 1 := rfl
  rw [this, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.beq_eq, decide_eq_true_iff]

theorem Face.contains_has {f : Face} {P p : ℕ} (h : f.contains P = true) (hp : P.testBit p = true) : f.has p = true := by
  have h : P &&& f.mask = P := Nat.eq_of_beq_eq_true h
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at hp
  exact Face.has_iff.2 hp.2

theorem points_testBit (a b c d : ℕ) : (points a b c d).testBit a = true ∧ (points a b c d).testBit b = true ∧
    (points a b c d).testBit c = true ∧ (points a b c d).testBit d = true := by
  have h : points a b c d = (1 <<< a ||| 1 <<< b) ||| (1 <<< c ||| 1 <<< d) := rfl
  have one (p : ℕ) : (1 <<< p).testBit p = true := by simp
  simp only [h, Nat.testBit_or, one, Bool.or_true, Bool.true_or, and_self]

theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by rw [Nat.blt_eq]

section solid

variable {F : List Face} {x N : ℕ → ℝ³}

theorem vec_edge {a b : ℕ} (ha : a < 8) (hb : b < 8) : vec x N (edge a b) = x a - x b := by
  have h : edge a b = 8 * a + b := rfl
  rw [vec, h, ite_eq_left (by omega), show (8 * a + b) / 8 = a by omega, show (8 * a + b) % 8 = b by omega]

theorem vec_normal (t : ℕ) : vec x N (Nat.add 64 t) = N t := by
  have h : Nat.add 64 t = 64 + t := rfl
  rw [vec, h, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem vec_of_lt {u : ℕ} (h : Nat.blt u 64 = true) : vec x N u = x (Nat.div u 8) - x (Nat.mod u 8) := by
  rw [vec, ite_eq_left (blt_iff.1 h)]; rfl

theorem vec_of_not_lt {u : ℕ} (h : Nat.blt u 64 = false) : vec x N u = N (Nat.sub u 64) := by
  rw [vec, ite_eq_right fun h' => by simp [blt_iff.2 h'] at h]; rfl

theorem div_lt {u : ℕ} (h : Nat.blt u 64 = true) : Nat.div u 8 < 8 := by
  have := blt_iff.1 h; show u / 8 < 8; omega

theorem mod_lt (u : ℕ) : Nat.mod u 8 < 8 := Nat.mod_lt _ (by norm_num)

variable (hS : Solid F x N)
include hS

theorem Solid.lt8 {t a : ℕ} (h : (face F t).has a = true) : a < 8 := (hS.lt h).trans (by norm_num)

theorem Solid.inner_self_pos {t : ℕ} (h : t < F.length) : 0 < ⟪N t, N t⟫ := real_inner_self_pos.2 (hS.normal_ne h)

/-- A vector is a multiple of another one, with a factor of this sign. -/
def Along (s : SignType) (w v : ℝ³) : Prop := ∃ c : ℝ, w = c • v ∧ SignType.sign c = s

omit hS in
theorem along_of_smul {s : SignType} {w v : ℝ³} {p q : ℝ} (hp : 0 < p) (h : p • w = q • v) (hq : SignType.sign q = s) : Along s w v :=
  ⟨p⁻¹ * q, by rw [mul_smul, ← h, inv_smul_smul₀ hp.ne'], by rw [sign_mul, sign_pos (inv_pos.2 hp), one_mul, hq]⟩

omit hS in
/-- The product of two determinants. -/
theorem det3_mul_det3 (a b c u v w : ℝ³) : det3 a b c * det3 u v w =
    ⟪a, u⟫ * (⟪b, v⟫ * ⟪c, w⟫ - ⟪b, w⟫ * ⟪c, v⟫) - ⟪a, v⟫ * (⟪b, u⟫ * ⟪c, w⟫ - ⟪b, w⟫ * ⟪c, u⟫) +
      ⟪a, w⟫ * (⟪b, u⟫ * ⟪c, v⟫ - ⟪b, v⟫ * ⟪c, u⟫) := by
  simp only [det3_expand, inner_coords]; ring

omit hS in
/-- The cross product of two vectors orthogonal to `n`. -/
theorem cross_of_orth {n u v : ℝ³} (hu : ⟪n, u⟫ = 0) (hv : ⟪n, v⟫ = 0) : ⟪n, n⟫ • cross u v = det3 u v n • n := by
  rw [inner_coords] at hu hv
  refine ext_coords ?_ ?_ ?_ <;>
    simp only [PiLp.smul_apply, smul_eq_mul, inner_coords, det3_expand, cross_apply_zero, cross_apply_one, cross_apply_two]
  · linear_combination (n 1 * v 2 - n 2 * v 1) * hu - (n 1 * u 2 - n 2 * u 1) * hv
  · linear_combination (n 2 * v 0 - n 0 * v 2) * hu - (n 2 * u 0 - n 0 * u 2) * hv
  · linear_combination (n 0 * v 1 - n 1 * v 0) * hu - (n 0 * u 1 - n 1 * u 0) * hv

theorem dirEdges_sound {a b c d : ℕ} {s : SignType} {e : ℕ} (h : dirEdges F a b c d = some (s, e)) :
    Along s (cross (x a - x b) (x c - x d)) (vec x N e) := by
  rw [dirEdges, force_eq] at h
  obtain ⟨t, ht, h⟩ := first_some h
  obtain ⟨hP, h⟩ := cond_some h
  obtain ⟨r, hr, h⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  obtain ⟨pa, pb, pc, pd⟩ := points_testBit a b c d
  have ha := Face.contains_has hP pa
  have hb := Face.contains_has hP pb
  have hc := Face.contains_has hP pc
  have hd := Face.contains_has hP pd
  rw [← hS.turn ha hb hd, ← hS.turn ha hb hc] at hr
  rw [vec_normal]
  refine along_of_smul (hS.inner_self_pos ht) (cross_of_orth (hS.plane ha hb) (hS.plane hc hd)) ?_
  rw [← minus_sound hr]
  congr 1
  simp only [det3_expand, PiLp.sub_apply]; ring

theorem dirNormals_sound {s t : ℕ} {r : SignType} {e : ℕ} (h : dirNormals F s t = some (r, e)) : Along r (cross (N s) (N t)) (vec x N e) := by
  simp only [dirNormals, force_eq] at h
  generalize hP : Nat.land (face F s).mask (face F t).mask = P at h
  generalize Nat.log2 P = b at h
  generalize Nat.log2 (Nat.sub P (Nat.shiftLeft 1 b)) = a at h
  generalize Nat.log2 (Nat.sub (face F s).mask P) = c at h
  obtain ⟨hc, h⟩ := cond_some h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨hab, hne⟩, hsc⟩, htc⟩ := hc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  have hab : P = 1 <<< a ||| 1 <<< b := Nat.eq_of_beq_eq_true hab
  have both {p : ℕ} (hp : P.testBit p = true) : (face F s).has p = true ∧ (face F t).has p = true := by
    rw [← show (face F s).mask &&& (face F t).mask = P from hP, Nat.testBit_and, Bool.and_eq_true] at hp
    exact ⟨Face.has_iff.2 hp.1, Face.has_iff.2 hp.2⟩
  obtain ⟨sa, ta⟩ := both (p := a) (by rw [hab]; simp)
  obtain ⟨sb, tb⟩ := both (p := b) (by rw [hab]; simp)
  have hne : x a - x b ≠ 0 := sub_ne_zero.2 (hS.vertex_ne (hS.lt sa) (hS.lt sb) (Nat.ne_of_beq_eq_false hne))
  rw [vec_edge (hS.lt8 sa) (hS.lt8 sb)]
  have o {n : ℝ³} (h : ⟪n, x a - x b⟫ = 0) : ⟪x a - x b, n⟫ = 0 := by rwa [real_inner_comm]
  have hpos := real_inner_self_pos.2 hne
  have hlt : s < F.length := by
    by_contra hn
    rw [face, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hn)] at sa
    simp [Face.has] at sa
  refine along_of_smul hpos (cross_of_orth (o (hS.plane sa sb)) (o (hS.plane ta tb))) ?_
  have key := det3_mul_det3 (N s) (N t) (x a - x b) (x a - x b) (x a - x c) (N s)
  rw [hS.plane sa sb, hS.plane sa hsc, hS.plane ta tb] at key
  rw [← hS.turn sa sb hsc, ← Left.sign_neg]
  refine sign_eq_of_mul_pos ?_
  have := mul_pos (mul_pos (hS.inner_self_pos hlt) (hS.above ta htc (hS.lt hsc))) hpos
  linarith only [key, this]

theorem dir_sound {u v : ℕ} {r : SignType} {e : ℕ} (h : dir F u v = some (r, e)) : Along r (cross (vec x N u) (vec x N v)) (vec x N e) := by
  unfold dir at h
  cases hu : Nat.blt u 64 <;> cases hv : Nat.blt v 64 <;> simp only [hu, hv, Bool.cond_true, Bool.cond_false, reduceCtorEq] at h
  · rw [vec_of_not_lt hu, vec_of_not_lt hv]; exact dirNormals_sound hS h
  · rw [vec_of_lt hu, vec_of_lt hv]; exact dirEdges_sound hS h

/-! ### Inner products -/

theorem oppositeNames_sound {a b n : ℕ} (ha : a < 8) (hb : b < 8) :
    AllNamed (vec x N) ⟪x a - x b, N n⟫ (oppositeNames F a b n) := by
  unfold oppositeNames
  split
  · rename_i m h
    obtain ⟨t, ht, h⟩ := first_some h
    simp only [force_eq] at h
    generalize Nat.log2 (Nat.land (face F t).mask (face F n).mask) = d at h
    generalize Nat.log2 (Nat.sub (Nat.land (face F t).mask (face F n).mask) (Nat.shiftLeft 1 d)) = c at h
    obtain ⟨hc, h⟩ := cond_some h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨ta, tb⟩, tc⟩, td⟩, nc⟩, nd⟩, ha'⟩, hk⟩ := hc
    obtain rfl := Option.some.inj h
    simp only [AllNamed, List.mem_singleton, forall_eq]
    refine named_det _ _ _ _ _ ?_
    have hk := known_iff.1 hk
    rw [← hS.turn tc td ta] at hk
    rw [vec_edge (hS.lt8 tc) (hS.lt8 td), vec_edge ha hb, vec_normal, ← hS.turn tc td ta]
    have swap (u v : ℝ³) (h : ⟪u, v⟫ = 0) : ⟪v, u⟫ = 0 := by rwa [real_inner_comm]
    have h1 := hS.plane nc nd
    have h2 := hS.plane ta tb
    have h3 := hS.plane tc td
    have h4 := hS.plane tc ta
    have h5 := hS.above nc ha' (hS.lt ta)
    have hN := hS.inner_self_pos ht
    -- The three vectors in the plane of `t` satisfy one linear relation.
    have rel : det3 (x c - x d) (x c - x a) (N t) * ⟪N n, x a - x b⟫ = det3 (x c - x d) (x a - x b) (N t) * ⟪N n, x c - x a⟫ := by
      have := det3_mul_inner_sub (x c - x d) (N t) (x c - x a) (x a - x b) (N n)
      have e : ⟪cross (x c - x a) (x a - x b), x c - x d⟫ = 0 := by
        have := cross_of_orth h4 h2
        have := congrArg (fun v => ⟪v, x c - x d⟫) this
        simp only [real_inner_smul_left, h3, mul_zero] at this
        exact (mul_eq_zero.1 this).resolve_left hN.ne'
      rw [e, swap _ _ h1] at this
      linarith
    have e := congrArg SignType.sign rel
    rw [sign_mul, sign_mul, sign_pos h5, mul_one] at e
    rw [← e, real_inner_comm, ← mul_assoc, sign_mul_self_of_ne hk, one_mul]
  · simp [AllNamed]

/-- The name of an inner product of an edge and a normal says what it should. -/
theorem edgeNormalNames_sound {a b n : ℕ} (ha : a < 8) (hb : b < 8) : ∀ m ∈ edgeNormalNames F (edge a b) n,
    SignType.sign ⟪x a - x b, N n⟫ = m.1 * SignType.sign ⟪vec x N m.2.1, N m.2.2⟫ := by
  unfold edgeNormalNames
  intro m hm
  rcases List.mem_cons.1 hm with rfl | hm
  · simp only [vec_edge ha hb, one_mul]
  split at hm
  · rename_i r s t h
    obtain ⟨s', -, h⟩ := first_some h
    split at h
    · rename_i r' t' h'
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨t'', -, h'⟩ := first_some h'
      obtain ⟨-, h'⟩ := cond_some h'
      split at h'
      · rename_i r'' e he
        obtain ⟨hu, h'⟩ := cond_some h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        rw [Bool.and_eq_true] at hu
        obtain ⟨hu, hr⟩ := hu
        have hr := sign_mul_self_of_ne (known_iff.1 hr)
        obtain rfl := Nat.eq_of_beq_eq_true hu
        obtain ⟨k, hk, hks⟩ := dirNormals_sound hS he
        rw [vec_edge ha hb] at hk
        have hk0 : SignType.sign ⟪x a - x b, N n⟫ * r'' = SignType.sign (det3 (N s') (N t'') (N n)) := by
          rw [← hks, ← sign_mul, det3, hk, real_inner_smul_left, mul_comm]
        have rot (u v w : ℝ³) : det3 u v w = det3 v w u := by simp only [det3_expand]; ring
        have base : SignType.sign ⟪x a - x b, N n⟫ = r'' * SignType.sign (det3 (N s') (N t'') (N n)) := by
          rw [← hk0, mul_comm r'', mul_assoc, hr, mul_one]
        rcases List.mem_append.1 hm with hm | hm
        · split at hm
          · rename_i r1 e1 h1
            obtain rfl := List.mem_singleton.1 hm
            obtain ⟨k1, hk1, hs1⟩ := dirNormals_sound hS h1
            rw [base, rot, det3, hk1, real_inner_smul_left, sign_mul, hs1, mul_assoc]
          · simp at hm
        · split at hm
          · rename_i r1 e1 h1
            obtain rfl := List.mem_singleton.1 hm
            obtain ⟨k1, hk1, hs1⟩ := dirNormals_sound hS h1
            rw [base, rot, rot, det3, hk1, real_inner_smul_left, sign_mul, hs1, mul_assoc]
          · simp at hm
      · simp at h'
    · simp at h
  · simp at hm

/-- An edge or its reverse is orthogonal to a normal, or the normal separates its ends. -/
theorem dotEdgeNormal_sound {a b n : ℕ} (ha : a < 7) (hb : b < 7) : AllNamed (vec x N) ⟪x a - x b, N n⟫ (dotEdgeNormal F a b n) := by
  have ha8 : a < 8 := ha.trans (by norm_num)
  have hb8 : b < 8 := hb.trans (by norm_num)
  unfold dotEdgeNormal
  cases h1 : (face F n).has a <;> cases h2 : (face F n).has b <;> simp only [Bool.cond_true, Bool.cond_false]
  · intro m hm
    obtain ⟨⟨s, e, k⟩, hk, hm⟩ := List.mem_flatMap.1 hm
    have hs := edgeNormalNames_sound hS (n := n) ha8 hb8 _ hk
    refine allNamed_scale hs ?_ m hm
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · simp only [Named, Key.val, vec_normal, one_mul]
    · cases he : Nat.blt e 64 <;> rw [he] at hm
      · simp at hm
      · rw [vec_of_lt he]
        exact oppositeNames_sound hS (div_lt he) (mod_lt e) m hm
  · refine allNamed_one (sign_neg ?_)
    have := hS.above h2 h1 ha
    rw [← neg_sub, inner_neg_right] at this
    rw [real_inner_comm]; linarith
  · refine allNamed_one (sign_pos ?_)
    rw [real_inner_comm]; exact hS.above h1 h2 hb
  · refine allNamed_one ?_
    rw [real_inner_comm, hS.plane h1 h2, sign_zero]

omit hS in
theorem nonzero_edge {u : ℕ} (hu : Nat.blt u 64 = true) (h : nonzero F u = true) :
    Nat.div u 8 < 7 ∧ Nat.mod u 8 < 7 ∧ Nat.div u 8 ≠ Nat.mod u 8 := by
  rw [nonzero, hu, Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨blt_iff.1 h.1.1, blt_iff.1 h.1.2, Nat.ne_of_beq_eq_false h.2⟩

omit hS in
theorem isEdge_iff {u : ℕ} (h : isEdge F u = true) : Nat.div u 8 < 7 ∧ Nat.mod u 8 < 7 ∧ Nat.div u 8 ≠ Nat.mod u 8 :=
  nonzero_edge (Bool.and_eq_true_iff.1 h).1 (Bool.and_eq_true_iff.1 h).2

omit hS in
theorem vec_of_isEdge {u : ℕ} (h : isEdge F u = true) : vec x N u = x (Nat.div u 8) - x (Nat.mod u 8) := vec_of_lt (Bool.and_eq_true_iff.1 h).1

theorem nonzero_sound {u : ℕ} (h : nonzero F u = true) : vec x N u ≠ 0 := by
  cases hu : Nat.blt u 64
  · rw [nonzero, hu, Bool.cond_false] at h
    rw [vec_of_not_lt hu]
    exact hS.normal_ne (blt_iff.1 h)
  · obtain ⟨h1, h2, h3⟩ := nonzero_edge hu h
    rw [vec_of_lt hu]
    exact sub_ne_zero.2 (hS.vertex_ne h1 h2 h3)

theorem dotSorted_sound (u v : ℕ) : AllNamed (vec x N) ⟪vec x N u, vec x N v⟫ (dotSorted F u v) := by
  unfold dotSorted
  cases h : Nat.beq u v && nonzero F u
  · cases h' : isEdge F u && !Nat.blt v 64 <;> simp only [Bool.cond_true, Bool.cond_false]
    · simp [AllNamed, Named, Key.val]
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h'
      have h1 := (Bool.and_eq_true_iff.1 h'.1).1
      obtain ⟨h2, h3, -⟩ := isEdge_iff h'.1
      rw [vec_of_lt h1, vec_of_not_lt h'.2]
      exact dotEdgeNormal_sound hS h2 h3
  · rw [Bool.and_eq_true] at h
    obtain rfl := Nat.eq_of_beq_eq_true h.1
    exact allNamed_one (sign_pos (real_inner_self_pos.2 (nonzero_sound hS h.2)))

theorem dotNames_sound (u v : ℕ) : AllNamed (vec x N) ⟪vec x N u, vec x N v⟫ (dotNames F u v) := by
  unfold dotNames
  cases Nat.ble u v
  · rw [real_inner_comm]; exact dotSorted_sound hS v u
  · exact dotSorted_sound hS u v

/-! ### Determinants -/

omit hS in
theorem det3_rot (u v w : ℝ³) : det3 u v w = det3 v w u := by simp only [det3_expand]; ring

omit hS in
theorem det3_swap (u v w : ℝ³) : det3 u v w = -det3 v u w := by simp only [det3_expand]; ring

omit hS in
/-- Sorting changes an alternating function by the sign of the permutation. -/
theorem sort3_sound {f : ℕ → ℕ → ℕ → ℝ} (h1 : ∀ p q r, f p q r = -f q p r) (h2 : ∀ p q r, f p q r = -f p r q) {s t : SignType} {p q r a b c : ℕ}
    (h : sort3 s p q r = (t, a, b, c)) : s * SignType.sign (f p q r) = t * SignType.sign (f a b c) := by
  unfold sort3 at h
  have e1 : f p q r = -f p r q := h2 _ _ _
  have e2 : f p q r = f r p q := by rw [h2, h1, neg_neg]
  have e3 : f p q r = -f q p r := h1 _ _ _
  have e4 : f p q r = f q r p := by rw [h1, h2, neg_neg]
  have e5 : f p q r = -f r q p := by rw [e4, h1]
  cases h3 : Nat.blt p q <;> cases h4 : Nat.blt q r <;> cases h5 : Nat.blt p r <;>
    simp only [h3, h4, h5, Bool.cond_true, Bool.cond_false, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;>
    first
    | rfl
    | (rw [e1, Left.sign_neg, mul_neg, neg_mul]; done)
    | (rw [e2]; done)
    | (rw [e3, Left.sign_neg, mul_neg, neg_mul]; done)
    | (rw [e4]; done)
    | (rw [e5, Left.sign_neg, mul_neg, neg_mul])

/-- The determinant of two sides of a triangle and a vector. -/
noncomputable def triangle (x : ℕ → ℝ³) (w : ℝ³) (p q r : ℕ) : ℝ := det3 (x p - x q) (x p - x r) w

omit hS in
theorem triangle_swap (w : ℝ³) (p q r : ℕ) : triangle x w p q r = -triangle x w q p r := by
  simp only [triangle, det3_expand, PiLp.sub_apply]; ring

omit hS in
theorem triangle_swap' (w : ℝ³) (p q r : ℕ) : triangle x w p q r = -triangle x w p r q := by
  simp only [triangle, det3_expand, PiLp.sub_apply]; ring

omit hS in
theorem corner_sound {a b c d : ℕ} {s : SignType} {p q r : ℕ} (h : corner a b c d = some (s, p, q, r)) (w : ℝ³) :
    SignType.sign (det3 (x a - x b) (x c - x d) w) = s * SignType.sign (triangle x w p q r) := by
  unfold corner at h
  cases h1 : Nat.beq a c <;> cases h2 : Nat.beq b d <;> cases h3 : Nat.beq a d <;> cases h4 : Nat.beq b c <;>
    simp only [h1, h2, h3, h4, Bool.cond_true, Bool.cond_false, reduceCtorEq] at h <;>
    rw [← sort3_sound (triangle_swap w) (triangle_swap' w) (Option.some.inj h)] <;>
    first
    | (obtain rfl := Nat.eq_of_beq_eq_true h1; rw [one_mul]; rfl)
    | (obtain rfl := Nat.eq_of_beq_eq_true h2; rw [one_mul]; congr 1
       simp only [triangle, det3_expand, PiLp.sub_apply]; ring)
    | (obtain rfl := Nat.eq_of_beq_eq_true h3; rw [neg_one_mul, ← Left.sign_neg]; congr 1
       simp only [triangle, det3_expand, PiLp.sub_apply]; ring)
    | (obtain rfl := Nat.eq_of_beq_eq_true h4; rw [neg_one_mul, ← Left.sign_neg]; congr 1
       simp only [triangle, det3_expand, PiLp.sub_apply]; ring)

omit hS in
theorem det3_of_orth {n u v : ℝ³} (hu : ⟪n, u⟫ = 0) (hv : ⟪n, v⟫ = 0) (w : ℝ³) : det3 u v w * ⟪n, n⟫ = det3 u v n * ⟪n, w⟫ := by
  have := congrArg (fun z => ⟪z, w⟫) (cross_of_orth hu hv)
  simp only [real_inner_smul_left] at this
  rw [det3, mul_comm]; exact this

omit hS in
theorem named_scale {v : ℕ → ℝ³} {r q : ℝ} {ns : List Name} (h : r = -q) (hn : AllNamed v q ns) : AllNamed v r (scale (-1) ns) :=
  allNamed_scale (by rw [h, Left.sign_neg, neg_one_mul]) hn

theorem bracketSorted_sound {p q r s : ℕ} (hp : p < 7) (hq : q < 7) (hr : r < 7) (hs : s < 7) :
    AllNamed (vec x N) (triangle x (x p - x s) p q r) (bracketSorted F p q r s) := by
  -- Three of the points on a face.
  have side {g : SignType} {p q r s : ℕ} (hs : s < 7) {n : Name} (h : first (fun t => bif (face F t).has p && (face F t).has q && (face F t).has r then
      some (bif (face F t).has s then 0 else g * (face F t).turn p q r, Key.one) else none) F.length = some n) :
      ∃ z, n = (z, .one) ∧ g * SignType.sign (triangle x (x p - x s) p q r) = z := by
    obtain ⟨t, ht, h⟩ := first_some h
    obtain ⟨hc, h⟩ := cond_some h
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨tp, tq⟩, tr⟩ := hc
    refine ⟨_, (Option.some.inj h).symm, ?_⟩
    have key := det3_of_orth (hS.plane tp tq) (hS.plane tp tr) (x p - x s)
    have hN := hS.inner_self_pos ht
    cases ts : (face F t).has s
    · rw [Bool.cond_false, ← hS.turn tp tq tr, triangle, sign_of_mul_eq hN key, sign_pos (hS.above tp ts hs), mul_one]
    · rw [hS.plane tp ts, mul_zero] at key
      rw [Bool.cond_true, triangle, (mul_eq_zero.1 key).resolve_right hN.ne', sign_zero, mul_zero]
  have e2 : triangle x (x p - x s) p q r = -triangle x (x p - x r) p q s := by simp only [triangle, det3_expand, PiLp.sub_apply]; ring
  have e3 : triangle x (x p - x s) p q r = triangle x (x p - x q) p r s := by simp only [triangle, det3_expand, PiLp.sub_apply]; ring
  have e4 : triangle x (x p - x s) p q r = -triangle x (x q - x p) q r s := by simp only [triangle, det3_expand, PiLp.sub_apply]; ring
  unfold bracketSorted
  dsimp only
  split
  · rename_i h; obtain ⟨z, rfl, hz⟩ := side hs h; exact allNamed_one (by rw [← hz, one_mul])
  · rename_i h; obtain ⟨z, rfl, hz⟩ := side hr h; exact allNamed_one (by rw [← hz, e2, Left.sign_neg, neg_one_mul])
  · rename_i h; obtain ⟨z, rfl, hz⟩ := side hq h; exact allNamed_one (by rw [← hz, e3, one_mul])
  · rename_i h; obtain ⟨z, rfl, hz⟩ := side hp h; exact allNamed_one (by rw [← hz, e4, Left.sign_neg, neg_one_mul])
  · intro n hn
    obtain rfl := List.mem_singleton.1 hn
    have lt8 {a : ℕ} (h : a < 7) : a < 8 := h.trans (by norm_num)
    simp only [Named, Key.val, one_mul, vec_edge (lt8 hp) (lt8 hq), vec_edge (lt8 hp) (lt8 hr), vec_edge (lt8 hp) (lt8 hs), triangle]

theorem bracketNames_sound {p q r s : ℕ} (hp : p < 7) (hq : q < 7) (hr : r < 7) (hs : s < 7) :
    AllNamed (vec x N) (triangle x (x p - x s) p q r) (bracketNames F p q r s) := by
  unfold bracketNames
  cases Nat.blt s p
  · cases Nat.blt s q
    · cases Nat.blt s r
      · exact bracketSorted_sound hS hp hq hr hs
      · refine named_scale ?_ (bracketSorted_sound hS hp hq hs hr)
        simp only [triangle, det3_expand, PiLp.sub_apply]; ring
    · have := bracketSorted_sound hS hp hs hq hr
      rwa [show triangle x (x p - x r) p s q = triangle x (x p - x s) p q r by simp only [triangle, det3_expand, PiLp.sub_apply]; ring] at this
  · refine named_scale ?_ (bracketSorted_sound hS hs hp hq hr)
    simp only [triangle, det3_expand, PiLp.sub_apply]; ring

theorem oppositeSides_sound {p q r c d : ℕ} (hp : p < 7) (hq : q < 7) (hr : r < 7) :
    AllNamed (vec x N) (triangle x (x c - x d) p q r) (oppositeSides F p q r c d) := by
  -- A side `a b` of the triangle and the edge `c d` on a face without the third point.
  have side {g : SignType} {a b o : ℕ} (ho : o < 7) {n : Name} (h : first (fun t => bif (face F t).has a && (face F t).has b && (face F t).has c &&
      (face F t).has d && !(face F t).has o then some (detInFace F g a b c d t) else none) F.length = some n) {r : ℝ}
      (hr : SignType.sign r = g * SignType.sign (det3 (x a - x b) (x c - x d) (x a - x o))) : Named (vec x N) r n := by
    obtain ⟨t, ht, h⟩ := first_some h
    obtain ⟨hc, h⟩ := cond_some h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨ta, tb⟩, tc⟩, td⟩, hto⟩ := hc
    obtain rfl := Option.some.inj h
    have hr : SignType.sign r = g * SignType.sign (det3 (x a - x b) (x c - x d) (N t)) := by
      rw [hr, sign_of_mul_eq (hS.inner_self_pos ht) (det3_of_orth (hS.plane ta tb) (hS.plane tc td) (x a - x o)), sign_pos (hS.above ta hto ho), mul_one]
    unfold detInFace
    split
    · rename_i s h
      rw [← hS.turn ta tb td, ← hS.turn ta tb tc] at h
      refine named_one ?_
      rw [hr, ← minus_sound h]
      congr 2
      simp only [det3_expand, PiLp.sub_apply]; ring
    · refine named_det _ _ _ _ _ ?_
      rw [vec_edge (hS.lt8 ta) (hS.lt8 tb), vec_edge (hS.lt8 tc) (hS.lt8 td), vec_normal, hr]
  unfold oppositeSides
  dsimp only
  split <;> intro m hm
  · rename_i h; obtain rfl := List.mem_singleton.1 hm
    refine side hr h ?_
    rw [show triangle x (x c - x d) p q r = -det3 (x p - x q) (x c - x d) (x p - x r) by simp only [triangle, det3_expand]; ring,
      Left.sign_neg, neg_one_mul]
  · rename_i h; obtain rfl := List.mem_singleton.1 hm
    refine side hq h ?_
    rw [show triangle x (x c - x d) p q r = det3 (x p - x r) (x c - x d) (x p - x q) by simp only [triangle, det3_expand]; ring, one_mul]
  · rename_i h; obtain rfl := List.mem_singleton.1 hm
    refine side hp h ?_
    rw [show triangle x (x c - x d) p q r = -det3 (x q - x r) (x c - x d) (x q - x p) by
      simp only [triangle, det3_expand, PiLp.sub_apply]; ring, Left.sign_neg, neg_one_mul]
  · simp at hm

theorem triangleNames_sound {p q r c d : ℕ} (hp : p < 7) (hq : q < 7) (hr : r < 7) (hc : c < 7) (hd : d < 7) :
    AllNamed (vec x N) (triangle x (x c - x d) p q r) (triangleNames F p q r c d) := by
  have lt8 {a : ℕ} (h : a < 7) : a < 8 := h.trans (by norm_num)
  -- The corner of the triangle that is used doesn't matter.
  have base {a : ℕ} (h : (Nat.beq a p || Nat.beq a q || Nat.beq a r) = true) (e : ℕ) :
      triangle x (x a - x e) p q r = triangle x (x p - x e) p q r := by
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h <;> obtain rfl := Nat.eq_of_beq_eq_true h <;> simp only [triangle, det3_expand, PiLp.sub_apply] <;> ring
  unfold triangleNames
  cases h : Nat.beq c p || Nat.beq c q || Nat.beq c r
  · cases h' : Nat.beq d p || Nat.beq d q || Nat.beq d r
    · intro n hn
      rcases List.mem_cons.1 hn with rfl | hn
      · simp only [Named, Key.val, one_mul, vec_edge (lt8 hp) (lt8 hq), vec_edge (lt8 hp) (lt8 hr), vec_edge (lt8 hc) (lt8 hd), triangle]
      · exact oppositeSides_sound hS hp hq hr n hn
    · refine named_scale ?_ (bracketNames_sound hS hp hq hr hc)
      rw [← base h']
      simp only [triangle, det3_expand, PiLp.sub_apply]; ring
  · rw [base h]; exact bracketNames_sound hS hp hq hr hd

omit hS in
theorem rotate_sound {α : Type} {f : ℕ → ℕ → ℕ → Option α} {P : α → ℝ → Prop} {v : ℕ → ℝ³} {u₁ u₂ u₃ : ℕ} {a : α}
    (h : rotate f u₁ u₂ u₃ = some a) (hf : ∀ {u₁ u₂ u₃ a}, f u₁ u₂ u₃ = some a → P a (det3 (v u₁) (v u₂) (v u₃))) :
    P a (det3 (v u₁) (v u₂) (v u₃)) := by
  unfold rotate at h
  split at h
  · rename_i h'; rw [h] at h'; exact hf h'
  split at h
  · rename_i h'; rw [h] at h'; rw [det3_rot]; exact hf h'
  · rw [det3_rot, det3_rot]; exact hf h

omit hS in
theorem sort3_lt {n : ℕ} {s t : SignType} {p q r a b c : ℕ} (h : sort3 s p q r = (t, a, b, c)) (hp : p < n) (hq : q < n) (hr : r < n) :
    a < n ∧ b < n ∧ c < n := by
  unfold sort3 at h
  cases h3 : Nat.blt p q <;> cases h4 : Nat.blt q r <;> cases h5 : Nat.blt p r <;>
    simp only [h3, h4, h5, Bool.cond_true, Bool.cond_false, Prod.mk.injEq] at h <;>
    obtain ⟨-, rfl, rfl, rfl⟩ := h <;> exact ⟨by assumption, by assumption, by assumption⟩

omit hS in
theorem corner_lt {n a b c d : ℕ} {s : SignType} {p q r : ℕ} (h : corner a b c d = some (s, p, q, r)) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n) :
    p < n ∧ q < n ∧ r < n := by
  unfold corner at h
  cases h1 : Nat.beq a c <;> cases h2 : Nat.beq b d <;> cases h3 : Nat.beq a d <;> cases h4 : Nat.beq b c <;>
    simp only [h1, h2, h3, h4, Bool.cond_true, Bool.cond_false, reduceCtorEq] at h <;>
    exact sort3_lt (Option.some.inj h) (by assumption) (by assumption) (by assumption)

theorem detNames_sound (u v w : ℕ) : AllNamed (vec x N) (det3 (vec x N u) (vec x N v) (vec x N w)) (detNames F u v w) := by
  unfold detNames
  cases h : Nat.beq u v || Nat.beq v w || Nat.beq w u
  · rw [Bool.cond_false]
    split
    · rename_i s e z h
      have := rotate_sound (v := vec x N) (P := fun a r => SignType.sign r = a.1 * SignType.sign ⟪vec x N a.2.1, vec x N a.2.2⟫) h
        fun {u₁ u₂ u₃ a} h => by
          obtain ⟨⟨s, e⟩, hd, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨c, hc, hs⟩ := dir_sound hS hd
          rw [det3, hc, real_inner_smul_left, sign_mul, hs]
      exact allNamed_scale this (dotNames_sound hS e z)
    · split
      · rename_i s p q r z h
        have := rotate_sound (v := vec x N) (P := fun a t => SignType.sign t = a.1 * SignType.sign (triangle x (vec x N a.2.2.2.2) a.2.1 a.2.2.1 a.2.2.2.1) ∧
            a.2.1 < 7 ∧ a.2.2.1 < 7 ∧ a.2.2.2.1 < 7 ∧ isEdge F a.2.2.2.2 = true) h
          fun {u₁ u₂ u₃ a} h => by
            obtain ⟨hc, h⟩ := cond_some h
            simp only [Bool.and_eq_true] at hc
            obtain ⟨⟨e1, e2⟩, e3⟩ := hc
            obtain ⟨⟨s, p, q, r⟩, hd, rfl⟩ := Option.map_eq_some_iff.1 h
            obtain ⟨a1, b1, -⟩ := isEdge_iff e1
            obtain ⟨a2, b2, -⟩ := isEdge_iff e2
            obtain ⟨h1, h2, h3⟩ := corner_lt hd a1 b1 a2 b2
            exact ⟨by rw [vec_of_isEdge e1, vec_of_isEdge e2]; exact corner_sound hd _, h1, h2, h3, e3⟩
        obtain ⟨h1, hp, hq, hr, hz⟩ := this
        obtain ⟨hc, hd, -⟩ := isEdge_iff hz
        have h2 := triangleNames_sound hS hp hq hr hc hd
        rw [← vec_of_isEdge hz] at h2
        exact allNamed_scale h1 h2
      · intro n hn
        obtain rfl := List.mem_singleton.1 hn
        have := sort3_sound (f := fun a b c => det3 (vec x N a) (vec x N b) (vec x N c)) (fun a b c => det3_swap _ _ _)
          (fun a b c => by rw [det3_rot, det3_swap, det3_rot, det3_rot]) (rfl : sort3 1 u v w = (_, _, _, _))
        rwa [one_mul] at this
  · refine allNamed_one ?_
    simp only [Bool.or_eq_true] at h
    rw [show det3 (vec x N u) (vec x N v) (vec x N w) = 0 by
      rcases h with (h | h) | h <;> obtain rfl := Nat.eq_of_beq_eq_true h <;> simp only [det3_expand] <;> ring, sign_zero]

/-! ### Inner products of cross products -/

theorem dotSign_sound {u v : ℕ} {s : SignType} (h : dotSign F u v = some s) : SignType.sign ⟪vec x N u, vec x N v⟫ = s := by
  unfold dotSign at h
  split at h
  · rename_i t ns h'
    have := dotNames_sound hS u v (t, .one) (by rw [h']; exact List.mem_cons_self)
    rw [Named, Key.val, sign_one, mul_one] at this
    rw [this]; exact Option.some.inj h
  · simp at h

theorem productNames_sound (a b c d : ℕ) : AllNamed (vec x N) (⟪vec x N a, vec x N c⟫ * ⟪vec x N b, vec x N d⟫) (productNames F a b c d) := by
  unfold productNames
  split
  · rename_i s h
    exact allNamed_scale (by rw [sign_mul, dotSign_sound hS h]) (dotNames_sound hS b d)
  · split
    · rename_i s h
      exact allNamed_scale (by rw [sign_mul, dotSign_sound hS h, mul_comm]) (dotNames_sound hS a c)
    · simp [AllNamed]

omit hS in
theorem binet (a b c d : ℝ³) : ⟪cross a b, cross c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  simp only [inner_coords, cross_apply_zero, cross_apply_one, cross_apply_two]; ring

theorem independent_sound {u v : ℕ} (h : independent F u v = true) : cross (vec x N u) (vec x N v) ≠ 0 := by
  intro h0
  have hb := binet (vec x N u) (vec x N v) (vec x N u) (vec x N v)
  rw [h0, inner_zero_left] at hb
  unfold independent at h
  cases hv : Nat.blt v 64 <;> rw [hv] at h
  · rw [Bool.cond_false] at h
    cases hu : Nat.blt u 64 <;> rw [hu] at h
    · simp only [Bool.cond_false, force_eq] at h
      generalize Nat.log2 (Nat.land (face F (Nat.sub u 64)).mask (face F (Nat.sub v 64)).mask) = a at h
      generalize Nat.log2 (Nat.sub (face F (Nat.sub u 64)).mask (Nat.land (face F (Nat.sub u 64)).mask (face F (Nat.sub v 64)).mask)) = b at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨ua, va⟩, ub⟩, vb⟩, hu0⟩ := h
      have hne := nonzero_sound hS hu0
      rw [vec_of_not_lt hu, vec_of_not_lt hv] at h0
      rw [vec_of_not_lt hu] at hne
      have h1 := hS.plane ua ub
      have h2 := hS.above va vb (hS.lt ub)
      have key : ⟪N (Nat.sub u 64), N (Nat.sub u 64)⟫ * ⟪N (Nat.sub v 64), x a - x b⟫ =
          ⟪N (Nat.sub u 64), N (Nat.sub v 64)⟫ * ⟪N (Nat.sub u 64), x a - x b⟫ := by
        have := binet (N (Nat.sub u 64)) (N (Nat.sub v 64)) (N (Nat.sub u 64)) (x a - x b)
        rw [h0, inner_zero_left, real_inner_comm (N (Nat.sub u 64)) (N (Nat.sub v 64))] at this
        linarith
      rw [h1, mul_zero] at key
      exact absurd key (mul_pos (real_inner_self_pos.2 hne) h2).ne'
    · simp only [Bool.cond_true, Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, hu0⟩, hv0⟩ := h
      have h3 := mul_pos (real_inner_self_pos.2 (nonzero_sound hS hu0)) (real_inner_self_pos.2 (nonzero_sound hS hv0))
      have h4 := hS.plane h1 h2
      rw [← vec_of_lt (N := N) hu, ← vec_of_not_lt (x := x) (N := N) hv] at h4
      rw [h4, mul_zero, sub_zero] at hb
      exact h3.ne hb
  · simp at h

omit hS in
theorem sort2_sound {f : ℕ → ℕ → ℝ} (hf : ∀ a b, f a b = -f b a) {s t : SignType} {u v a b : ℕ} (h : wedgeName.sort2 s u v = (t, a, b)) :
    s * SignType.sign (f u v) = t * SignType.sign (f a b) := by
  unfold wedgeName.sort2 at h
  cases h' : Nat.blt u v <;> simp only [h', Bool.cond_true, Bool.cond_false, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h
  · rw [hf, Left.sign_neg, mul_neg, neg_mul]
  · rfl

omit hS in
theorem wedgeName_sound (v : ℕ → ℝ³) (a b c d : ℕ) : Named v ⟪cross (v a) (v b), cross (v c) (v d)⟫ (wedgeName a b c d) := by
  unfold wedgeName
  split
  rename_i s a' b' h1
  split
  rename_i t c' d' h2
  have e1 := sort2_sound (f := fun a b => ⟪cross (v a) (v b), cross (v c) (v d)⟫) (fun a b => by simp only [binet]; ring) h1
  have e2 := sort2_sound (f := fun c d => ⟪cross (v a') (v b'), cross (v c) (v d)⟫) (fun a b => by simp only [binet]; ring) h2
  have e : SignType.sign ⟪cross (v a) (v b), cross (v c) (v d)⟫ = t * SignType.sign ⟪cross (v a') (v b'), cross (v c') (v d')⟫ := by
    rw [← e2, ← e1, one_mul]
  cases Nat.blt a' c' || Nat.beq a' c' && Nat.ble b' d'
  · exact e.trans (by rw [real_inner_comm]; rfl)
  · exact e

theorem wedgeNames_sound (a b c d : ℕ) :
    AllNamed (vec x N) ⟪cross (vec x N a) (vec x N b), cross (vec x N c) (vec x N d)⟫ (wedgeNames F a b c d) := by
  have self : AllNamed (vec x N) ⟪cross (vec x N a) (vec x N b), cross (vec x N c) (vec x N d)⟫ [wedgeName a b c d] := by
    simpa [AllNamed] using wedgeName_sound (vec x N) a b c d
  have cons {ns : List Name} (h : AllNamed (vec x N) ⟪cross (vec x N a) (vec x N b), cross (vec x N c) (vec x N d)⟫ ns) :
      AllNamed (vec x N) ⟪cross (vec x N a) (vec x N b), cross (vec x N c) (vec x N d)⟫ (wedgeName a b c d :: ns) := by
    exact List.forall_mem_cons.2 ⟨wedgeName_sound _ _ _ _ _, h⟩
  have zero {u v : ℕ} (h : dotSign F u v = some 0) : ⟪vec x N u, vec x N v⟫ = 0 := sign_eq_zero_iff.1 (dotSign_sound hS h)
  have case1 (h : ⟪vec x N a, vec x N d⟫ * ⟪vec x N b, vec x N c⟫ = 0) :
      AllNamed (vec x N) ⟪cross (vec x N a) (vec x N b), cross (vec x N c) (vec x N d)⟫ (wedgeName a b c d :: productNames F a b c d) := by
    refine cons ?_
    rw [binet, h, sub_zero]; exact productNames_sound hS a b c d
  have case2 (h : ⟪vec x N a, vec x N c⟫ * ⟪vec x N b, vec x N d⟫ = 0) :
      AllNamed (vec x N) ⟪cross (vec x N a) (vec x N b), cross (vec x N c) (vec x N d)⟫ (wedgeName a b c d :: scale (-1) (productNames F a b d c)) :=
    cons (named_scale (by rw [binet, h, zero_sub]) (productNames_sound hS a b d c))
  unfold wedgeNames
  cases h0 : Nat.beq a b || Nat.beq c d
  case true =>
    rw [Bool.cond_true]
    refine allNamed_one ?_
    have cross_same (u : ℝ³) : cross u u = 0 := by
      ext i; fin_cases i <;> simp [cross_apply_zero, cross_apply_one, cross_apply_two, mul_comm]
    rcases (Bool.or_eq_true _ _).mp h0 with h | h <;> obtain rfl := Nat.eq_of_beq_eq_true h
    · rw [cross_same, inner_zero_left, sign_zero]
    · rw [cross_same, inner_zero_right, sign_zero]
  rw [Bool.cond_false]
  split
  · rename_i s e h
    obtain ⟨k, hk, hs⟩ := dir_sound hS h
    refine allNamed_scale ?_ (detNames_sound hS e c d)
    rw [hk, real_inner_smul_left, sign_mul, hs, det3_rot, det3, real_inner_comm]
  split
  · rename_i s e h
    obtain ⟨k, hk, hs⟩ := dir_sound hS h
    refine allNamed_scale ?_ (detNames_sound hS a b e)
    rw [hk, real_inner_smul_right, sign_mul, hs, det3]
  cases h : Nat.beq a c && Nat.beq b d && independent F a b
  · rw [Bool.cond_false]
    split
    · rename_i h; exact case1 (by rw [zero h, zero_mul])
    · rename_i h _; exact case1 (by rw [zero h, mul_zero])
    · split
      · rename_i h; exact case2 (by rw [zero h, zero_mul])
      · rename_i h _; exact case2 (by rw [zero h, mul_zero])
      · exact self
  · simp only [Bool.and_eq_true] at h
    obtain rfl := Nat.eq_of_beq_eq_true h.1.1
    obtain rfl := Nat.eq_of_beq_eq_true h.1.2
    exact allNamed_one (sign_pos (real_inner_self_pos.2 (independent_sound hS h.2)))

end solid

end Minimality.SignCore
