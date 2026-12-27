module

public import Minimality.SignCore.Relation
public import Minimality.Type21SAT.Lex2
public import Minimality.SplitLeaf

@[expose] public section

/-!
# Sign cores (5): leaves

A leaf is a way to look at the solid from which it passes through itself. It is along `u`, turned a little toward `d`, and then a little toward a normal `n` or `-n`. A state
can show that the leaf applies: it tells which faces point to the viewer (`facing`) and enough about the heights (`above`). All these are signs of `⟪z, v⟫` for the view `v`, so the
first of `⟪z, u⟫`, `⟪z, d⟫` and `⟪z, ±n⟫` that isn't zero determines them (`exists_view`). There are two kinds of leaves. In a plain leaf the
outline of the solid doesn't go up and down twice (`unimodal`), and then the solid has an inward motion by `s0x_lex2_rupert`. In a split leaf, the heights over a corner of the
outline agree with the slopes against one side of it (`rises`), and `split_lex2_rupert` gives the motion.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset

namespace Minimality.SignCore

/-- The signs that `s q` can't have in this state, where `q` is a number with these names. -/
def excluded (K C : ℕ) (s : SignType) (ns : List Name) : ℕ :=
  match find K ns with
  | none => 0
  | some (t, i) => match s * t with
    | 0 => 5
    | 1 => factsAt C i
    | -1 => at3 0o73516240 (factsAt C i)

theorem excluded_sound {v : ℕ → ℝ³} {K C : ℕ} (hC : Valid (atomSign v K) C) {s : SignType} {ns : List Name} {q : ℝ} (hq : AllNamed v q ns) :
    (excluded K C s ns).testBit (bit (SignType.sign ((s : ℝ) * q))) = false := by
  have sg : SignType.sign ((s : ℝ) * q) = s * SignType.sign q := by rw [sign_mul]; congr 1; cases s <;> simp
  unfold excluded
  split
  · exact Nat.zero_testBit _
  · rename_i t i h
    rw [sg, find_sound hq h, ← mul_assoc]
    have h1 := hC.factsAt i
    have h2 := factsAt_lt C i
    generalize factsAt C i = e at h1 h2
    generalize atomSign v K i = a at h1
    generalize s * t = r
    revert h1
    interval_cases e <;> cases a <;> cases r <;> decide

theorem testBit_zero (n : ℕ) : n.testBit 0 = !Nat.beq (Nat.land n 1) 0 := by
  have : Nat.land n 1 = n % 2 := Nat.and_one_is_mod n
  rw [this, Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> rfl

theorem testBit_one (n : ℕ) : n.testBit 1 = !Nat.beq (Nat.land n 2) 0 := by
  have h : n &&& 2 = if n.testBit 1 then 2 else 0 := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, show 2 = 2 ^ 1 from rfl, Nat.testBit_two_pow]
    by_cases hi : 1 = i
    · subst hi; cases n.testBit 1 <;> simp; rfl
    · cases n.testBit 1 <;> simp [hi, Nat.testBit_two_pow_of_ne (n := 1) hi]
  rw [show Nat.land n 2 = _ from h]; cases n.testBit 1 <;> rfl

/-- The sign of the first number that is not zero, if the state tells it. The state can leave open which one this is: then all until the last one have the same sign or are zero. The signs
in the set `m` are excluded for the numbers before. -/
def lexSign (K C m : ℕ) (l : List (SignType × List Name)) : Option SignType :=
  List.rec (fun _ => none) (fun a _ next m => force (excluded K C a.1 a.2) fun e => force (Nat.land m e) fun m =>
    bif Nat.beq m 0 then none else bif Nat.beq (Nat.land e 2) 0 then next m else bif Nat.beq (Nat.land m 1) 0 then some (-1) else some 1) l m

theorem lexSign_nil (K C m : ℕ) : lexSign K C m [] = none := rfl

theorem lexSign_cons (K C m : ℕ) (a : SignType × List Name) (l : List (SignType × List Name)) : lexSign K C m (a :: l) =
    force (excluded K C a.1 a.2) fun e => force (Nat.land m e) fun m =>
      bif Nat.beq m 0 then none else bif Nat.beq (Nat.land e 2) 0 then lexSign K C m l else bif Nat.beq (Nat.land m 1) 0 then some (-1) else some 1 := rfl

/-- The sign of the first number that is not zero. -/
noncomputable def firstSign : List ℝ → SignType
  | [] => 0
  | r :: rs => if r = 0 then firstSign rs else SignType.sign r

theorem lexSign_sound {v : ℕ → ℝ³} {K C : ℕ} (hC : Valid (atomSign v K) C) {l : List (SignType × List Name)} {rs : List ℝ}
    (h : List.Forall₂ (fun a r => ∃ q, AllNamed v q a.2 ∧ r = a.1 * q) l rs) {s : SignType} (hs : lexSign K C 5 l = some s) : firstSign rs = s := by
  suffices ∀ m, Nat.land m 5 = m → lexSign K C m l = some s → firstSign rs = s ∧ s ≠ 0 ∧ m.testBit (bit (-s)) = true from (this 5 rfl hs).1
  clear hs
  induction h with
  | nil => intro m _ h; simp [lexSign] at h
  | @cons a r l rs h _ ih =>
    intro m hm h'
    obtain ⟨q, hq, rfl⟩ := h
    have he := excluded_sound hC (s := a.1) hq
    simp only [lexSign_cons, force_eq] at h'
    generalize (a.1 : ℝ) * q = r at he
    generalize excluded K C a.1 a.2 = e at he h'
    have hm' : Nat.land (Nat.land m e) 5 = Nat.land m e := by
      show m &&& e &&& 5 = m &&& e
      rw [Nat.and_assoc, Nat.and_comm e, ← Nat.and_assoc, show m &&& 5 = m from hm]
    have both {b : ℕ} (h : (Nat.land m e).testBit b = true) : m.testBit b = true ∧ e.testBit b = true := by
      rwa [show Nat.land m e = m &&& e from rfl, Nat.testBit_and, Bool.and_eq_true] at h
    -- If the signs `0` and `-s` are excluded for a number, then it has the sign `s`.
    have only {s t : SignType} (h0 : e.testBit 1 = true) (h1 : e.testBit (bit (-s)) = true) (hs : s ≠ 0) (ht : e.testBit (bit t) = false) : t = s := by
      cases s <;> cases t <;> simp_all [bit]
    cases h0 : Nat.beq (Nat.land m e) 0 <;> rw [h0] at h'
    · rw [Bool.cond_false] at h'
      cases h2 : Nat.beq (Nat.land e 2) 0 <;> rw [h2] at h'
      · have e1 : e.testBit 1 = true := by rw [testBit_one, h2]; rfl
        have hs : s ≠ 0 ∧ (Nat.land m e).testBit (bit (-s)) = true := by
          rw [Bool.cond_false] at h'
          cases h3 : Nat.beq (Nat.land (Nat.land m e) 1) 0 <;> rw [h3] at h'
          · obtain rfl := Option.some.inj h'
            exact ⟨by decide, by rw [show bit (-1) = 0 from rfl, testBit_zero, h3]; rfl⟩
          · obtain rfl := Option.some.inj h'
            refine ⟨by decide, ?_⟩
            have h3 : (Nat.land m e).testBit 0 = false := by rw [testBit_zero, h3]; rfl
            rw [show bit (- -1) = 2 from rfl]
            by_contra h4
            rw [← hm'] at h0 h3 h4
            have h6 : Nat.land (Nat.land m e) 5 < 8 := (Nat.and_le_right (n := Nat.land m e) (m := 5)).trans_lt (by norm_num)
            have h7 : (Nat.land (Nat.land m e) 5).testBit 1 = false := by
              show (Nat.land m e &&& 5).testBit 1 = false
              rw [Nat.testBit_and, show (5 : ℕ).testBit 1 = false from rfl, Bool.and_false]
            generalize Nat.land (Nat.land m e) 5 = n at h0 h3 h4 h6 h7
            revert h0 h3 h4 h7
            interval_cases n <;> decide
        obtain ⟨hs, h3⟩ := hs
        obtain rfl := only e1 (both h3).2 hs he
        exact ⟨by rw [firstSign, ite_eq_right fun h => hs (by rw [h, sign_zero])], hs, (both h3).1⟩
      · obtain ⟨h4, hs, h3⟩ := ih _ hm' h'
        refine ⟨?_, hs, (both h3).1⟩
        rw [firstSign]
        split_ifs with hr
        · exact h4
        · have h5 := (both h3).2
          have hr : SignType.sign r ≠ 0 := fun h => hr (sign_eq_zero_iff.1 h)
          generalize SignType.sign r = t at he hr
          cases s <;> cases t <;> simp_all [bit]
    · simp at h'

theorem firstSign_neg {p : ℝ} {rs : List ℝ} (h : firstSign (p :: rs) = -1) : firstSign ((p :: rs).map fun r => -r) = 1 := by
  have key : ∀ rs : List ℝ, firstSign (rs.map fun r => -r) = -firstSign rs := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.map_cons, firstSign, firstSign, ih, Left.sign_neg]
      by_cases hr : r = 0 <;> simp [hr]
  rw [key, h]; rfl

theorem firstSign_pos2 {p q : ℝ} (h : firstSign [p, q] = 1) : 0 < p ∨ p = 0 ∧ 0 < q := by
  simp only [firstSign] at h
  split_ifs at h with h1 h2
  · exact .inr ⟨h1, sign_eq_one_iff.1 h⟩
  · exact .inl (sign_eq_one_iff.1 h)

/-! ### The faces and the outline -/

/-- A way to look at the solid: along the gradient of `along`, turned toward that of `turned` times the sign `turn`, and then to the normal of `normal` times the sign `tilt`. The
outline is given by its vertices, counterclockwise or clockwise. In a split leaf, `splitSign` is not zero, and the split is at the side that starts at the vertex number `splitSide` of
the outline and at its corner number `splitCorner`. -/
structure Leaf where
  along : Functional
  turned : Functional
  turn : SignType
  normal : ℕ
  tilt : SignType
  splitSign : SignType
  splitSide : ℕ
  splitCorner : ℕ
  outline : List ℕ

namespace Leaf
variable (F : List Face) (K C : ℕ) (l : Leaf)

/-- Whether a face points to the viewer (1) or away (-1), if the state says so. -/
def facing (t : ℕ) : Option SignType :=
  lexSign K C 5 [(1, l.along.names F (Nat.add 64 t)), (l.turn, l.turned.names F (Nat.add 64 t)), (l.tilt, dotNames F (Nat.add 64 l.normal) (Nat.add 64 t))]

/-- Whether `p` is higher (1) or lower (-1) than `q`, if the state says so. -/
def above (p q : ℕ) : Option SignType :=
  let signs (s : SignType) (e : ℕ) : Option SignType :=
    lexSign K C 5 [(s, l.along.names F e), (s * l.turn, l.turned.names F e), (s * l.tilt, dotNames F (Nat.add 64 l.normal) e)]
  bif Nat.blt p q then signs 1 (edge p q) else signs (-1) (edge q p)

/-- The set of the faces among the first `n` that point to the viewer, if this is known for all of them. -/
def front : ℕ → Option ℕ
  | 0 => some 0
  | n + 1 => match l.facing F K C n with
    | some 1 => (front n).map fun U => Nat.lor U (Nat.shiftLeft 1 n)
    | some (-1) => front n
    | _ => none

/-- Bit `8 p + q` is set if `p` is known to be higher than `q`, for points of the list and the ones after them. -/
def order : List ℕ → ℕ
  | [] => 0
  | p :: ps => ps.foldl (fun A q => force A fun A => match l.above F K C p q with
      | some 1 => Nat.lor A (Nat.shiftLeft 1 (edge p q))
      | some (-1) => Nat.lor A (Nat.shiftLeft 1 (edge q p))
      | _ => A) (order ps)

/-- Vertex `i` of the outline, cyclically. -/
def vertex (i : ℕ) : ℕ := l.outline.getD (Nat.mod i l.outline.length) 0

/-- A side of the outline: two faces meet there, one of them in the set `U` and the other not. -/
def side (U p q : ℕ) : Bool :=
  let on (front : Bool) : Option ℕ := first (fun t => bif (face F t).has p && (face F t).has q && Bool.beq (Nat.beq (Nat.land (Nat.shiftRight U t) 1) 1) front then
    some t else none) F.length
  match on true, on false with
  | some a, some b => Nat.beq (Nat.land (face F a).mask (face F b).mask) (Nat.lor (Nat.shiftLeft 1 p) (Nat.shiftLeft 1 q))
  | _, _ => false

/-- `f` is true for all numbers less than `n`. -/
def all (f : ℕ → Bool) : ℕ → Bool := Nat.rec true fun n rest => f n && rest

/-- The set `A` of pairs shows that no two vertices are at least as low as two others that separate them along the outline. -/
def unimodal (A k : ℕ) : Bool :=
  let higher (i j : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight A (edge (l.vertex i) (l.vertex j))) 1) 1
  all (fun i => all (fun d => all (fun c => all (fun b => Nat.beq b 0 || higher (Nat.add i b) i || higher (Nat.add i b) (Nat.add i c) ||
    higher (Nat.add i d) i || higher (Nat.add i d) (Nat.add i c)) c) d) k) k

/-- The sign of `det (x p - x q, x r - x s, v)` for the view `v`, if it is known and not zero. -/
def slope (p q r s : ℕ) : Option SignType :=
  let e := bif Nat.blt p q then edge p q else edge q p
  let f := bif Nat.blt r s then edge r s else edge s r
  let o : SignType := bif xor (Nat.blt p q) (Nat.blt r s) then -1 else 1
  let names : Functional → List Name
    | .dot v => detNames F e f v
    | .det v w => wedgeNames F e f v w
    | .wedge _ _ => []
  lexSign K C 5 [(o, names l.along), (o * l.turn, names l.turned), (o * l.tilt, detNames F e f (Nat.add 64 l.normal))]

/-- For all sides but the one of the split, and their ends other than the corner of the split, the height over this corner and the slope against the side have the product `splitSign`. -/
def rises (k : ℕ) : Bool :=
  let row (j : ℕ) (r : SignType) : Bool := Nat.beq (Nat.mod j k) l.splitCorner || match l.above F K C (l.vertex j) (l.vertex l.splitCorner) with
    | some s => match s * r * l.splitSign with
      | 1 => true
      | _ => false
    | none => false
  Nat.blt l.splitSide k && Nat.blt l.splitCorner k && !Nat.beq l.splitCorner l.splitSide && !Nat.beq l.splitCorner (Nat.mod (Nat.succ l.splitSide) k) &&
    all (fun i => Nat.beq i l.splitSide || match l.slope F K C (l.vertex (Nat.succ i)) (l.vertex i) (l.vertex (Nat.succ l.splitSide)) (l.vertex l.splitSide) with
      | some r => row i r && row (Nat.succ i) r
      | none => false) k

/-- The state shows that the leaf applies. -/
def applies : Bool :=
  match l.front F K C F.length with
  | none => false
  | some U => force U fun U => force l.outline.length fun k =>
      Nat.ble 3 k && all (fun i => side F U (l.vertex i) (l.vertex (Nat.succ i))) k && all (fun i => all (fun j => !Nat.beq (l.vertex i) (l.vertex j)) i) k &&
      match l.splitSign with
      | 0 => (first (fun t => bif Nat.beq (Nat.land (excluded K C 1 (l.along.names F (Nat.add 64 t))) 2) 0 then none else some t) F.length).isSome &&
          force (l.order F K C l.outline) fun A => l.unimodal A k
      | _ => l.rises F K C k

end Leaf

/-! ### Soundness -/

theorem Leaf.all_iff {f : ℕ → Bool} : ∀ {n : ℕ}, Leaf.all f n = true ↔ ∀ i < n, f i = true
  | 0 => by simp [Leaf.all]
  | n + 1 => by rw [show Leaf.all f (n + 1) = (f n && Leaf.all f n) from rfl, Bool.and_eq_true, Leaf.all_iff, Nat.forall_lt_succ_right, and_comm]

theorem beq_bit {A n : ℕ} : Nat.beq (Nat.land (Nat.shiftRight A n) 1) 1 = A.testBit n := by
  have : Nat.beq (Nat.land (Nat.shiftRight A n) 1) 1 = Nat.beq (A >>> n &&& 1) 1 := rfl
  rw [this, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

section
variable {F : List Face} {x N : ℕ → ℝ³} {K C : ℕ} (l : Leaf) (hS : Solid F x N) (hC : Valid (atomSign (vec x N) K) C)

/-- The three directions of the view. -/
noncomputable def Leaf.u (x N : ℕ → ℝ³) : ℝ³ := l.along.grad (vec x N)
noncomputable def Leaf.d (x N : ℕ → ℝ³) : ℝ³ := (l.turn : ℝ) • l.turned.grad (vec x N)
noncomputable def Leaf.w (N : ℕ → ℝ³) : ℝ³ := (l.tilt : ℝ) • N l.normal

include hS hC

theorem Leaf.facing_sound {t : ℕ} {s : SignType} (h : l.facing F K C t = some s) :
    firstSign [⟪N t, l.u x N⟫, ⟪N t, l.d x N⟫, ⟪N t, l.w N⟫] = s := by
  refine lexSign_sound hC (.cons ⟨_, l.along.names_sound hS _, ?_⟩ (.cons ⟨_, l.turned.names_sound hS _, ?_⟩ (.cons ⟨_, dotNames_sound hS _ _, ?_⟩ .nil))) h
  · rw [vec_normal, real_inner_comm]; simp [Leaf.u]
  · rw [vec_normal, real_inner_comm, Leaf.d, real_inner_smul_left]
  · rw [vec_normal, vec_normal, real_inner_comm, Leaf.w, real_inner_smul_left]

theorem Leaf.above_sound {p q : ℕ} (hp : p < 8) (hq : q < 8) {s : SignType} (h : l.above F K C p q = some s) :
    firstSign [⟪x p - x q, l.u x N⟫, ⟪x p - x q, l.d x N⟫, ⟪x p - x q, l.w N⟫] = s := by
  have signs {o : SignType} {e : ℕ} (ho : (o : ℝ) • vec x N e = x p - x q)
      (h : lexSign K C 5 [(o, l.along.names F e), (o * l.turn, l.turned.names F e), (o * l.tilt, dotNames F (Nat.add 64 l.normal) e)] = some s) :
      firstSign [⟪x p - x q, l.u x N⟫, ⟪x p - x q, l.d x N⟫, ⟪x p - x q, l.w N⟫] = s := by
    refine lexSign_sound hC (.cons ⟨_, l.along.names_sound hS _, ?_⟩ (.cons ⟨_, l.turned.names_sound hS _, ?_⟩ (.cons ⟨_, dotNames_sound hS _ _, ?_⟩ .nil))) h <;>
      rw [← ho, real_inner_smul_left, real_inner_comm]
    · rfl
    · rw [Leaf.d, real_inner_smul_left, SignType.coe_mul, mul_assoc]
    · rw [vec_normal, Leaf.w, real_inner_smul_left, SignType.coe_mul, mul_assoc]
  unfold Leaf.above at h
  cases hpq : Nat.blt p q <;> simp only [hpq, Bool.cond_true, Bool.cond_false] at h
  · exact signs (by rw [vec_edge hq hp]; simp) h
  · exact signs (by rw [vec_edge hp hq]; simp) h

theorem Leaf.slope_sound {p q r t : ℕ} (hp : p < 8) (hq : q < 8) (hr : r < 8) (ht : t < 8) {s : SignType} (h : l.slope F K C p q r t = some s) :
    firstSign [det3 (x p - x q) (x r - x t) (l.u x N), det3 (x p - x q) (x r - x t) (l.d x N), det3 (x p - x q) (x r - x t) (l.w N)] = s := by
  have names (e f : ℕ) (g : Functional) : AllNamed (vec x N) (det3 (vec x N e) (vec x N f) (g.grad (vec x N))) (match g with
      | .dot v => detNames F e f v
      | .det v w => wedgeNames F e f v w
      | .wedge _ _ => []) := by
    cases g with
    | dot v => exact detNames_sound hS e f v
    | det v w => exact wedgeNames_sound hS e f v w
    | wedge v w => simp [AllNamed]
  unfold Leaf.slope at h
  dsimp only at h
  refine lexSign_sound hC (.cons ⟨_, names _ _ l.along, ?_⟩ (.cons ⟨_, names _ _ l.turned, ?_⟩ (.cons ⟨_, detNames_sound hS _ _ _, ?_⟩ .nil))) h <;>
    simp only [Leaf.u, Leaf.d, Leaf.w, vec_normal] <;> cases hpq : Nat.blt p q <;> cases hrt : Nat.blt r t <;>
    simp only [Bool.cond_true, Bool.cond_false, vec_edge hp hq, vec_edge hq hp, vec_edge hr ht, vec_edge ht hr] <;>
    cases l.turn <;> cases l.tilt <;> simp [det3_expand] <;> ring

omit hS hC in
/-- The signs for a view next to `u` in the direction `d`, with a tilt to `w`: the first that isn't zero for `u`, `d` and `w`. -/
theorem exists_turned (u d w : ℝ³) (zs : Finset ℝ³) :
    ∃ v : ℝ³, (u ≠ 0 → v ≠ 0) ∧ ∀ z ∈ zs, firstSign [⟪z, v⟫, ⟪z, w⟫] = firstSign [⟪z, u⟫, ⟪z, d⟫, ⟪z, w⟫] := by
  have one (z : ℝ³) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), firstSign [⟪z, u + ε • d⟫, ⟪z, w⟫] = firstSign [⟪z, u⟫, ⟪z, d⟫, ⟪z, w⟫] := by
    simp only [inner_add_right, real_inner_smul_right]
    generalize ⟪z, u⟫ = a
    generalize ⟪z, d⟫ = b
    by_cases hp : 0 < a ∨ a = 0 ∧ 0 < b
    · filter_upwards [eventually_pos_affine hp] with ε hε
      rcases hp with h | ⟨rfl, h⟩ <;> simp_all [firstSign, ne_of_gt]
    by_cases hn : 0 < -a ∨ -a = 0 ∧ 0 < -b
    · filter_upwards [eventually_pos_affine hn] with ε hε
      have hε : a + ε * b < 0 := by linarith
      rw [show firstSign [a + ε * b, ⟪z, w⟫] = -1 by simp [firstSign, hε, hε.ne]]
      rcases hn with h | ⟨h, h'⟩
      · have h : a < 0 := by linarith
        simp [firstSign, h, h.ne]
      · have h' : b < 0 := by linarith
        simp [firstSign, neg_eq_zero.1 h, h', h'.ne]
    · have ha : a = 0 := by
        rcases lt_trichotomy a 0 with h | h | h
        exacts [absurd (.inl (by linarith)) hn, h, absurd (.inl h) hp]
      have hb : b = 0 := by
        rcases lt_trichotomy b 0 with h | h | h
        exacts [absurd (.inr ⟨by linarith, by linarith⟩) hn, h, absurd (.inr ⟨ha, h⟩) hp]
      exact .of_forall fun ε => by simp [firstSign, ha, hb]
  have ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u ≠ 0 → u + ε • d ≠ 0 := by
    by_cases hu : u = 0
    · exact .of_forall fun ε h => absurd hu h
    filter_upwards [eventually_pos_affine (A := ⟪u, u⟫) (B := ⟪u, d⟫) (.inl (real_inner_self_pos.2 hu))] with ε hε _ h0
    rw [← real_inner_smul_right, ← inner_add_right, h0, inner_zero_right] at hε
    exact lt_irrefl _ hε
  obtain ⟨ε, h1, h2⟩ := (ne.and ((Filter.eventually_all_finset zs).2 fun z _ => one z)).exists
  exact ⟨_, h1, h2⟩

/-- A view with a tilt that has the signs of the leaf. -/
theorem Leaf.exists_view : ∃ v : ℝ³, (l.u x N ≠ 0 → v ≠ 0) ∧
    (∀ t < F.length, ∀ s, l.facing F K C t = some s → firstSign [⟪N t, v⟫, ⟪N t, l.w N⟫] = s) ∧
    (∀ p < 8, ∀ q < 8, ∀ s, l.above F K C p q = some s → firstSign [⟪x p - x q, v⟫, ⟪x p - x q, l.w N⟫] = s) ∧
    (∀ p < 8, ∀ q < 8, ∀ r < 8, ∀ t < 8, ∀ s, l.slope F K C p q r t = some s →
      firstSign [det3 (x p - x q) (x r - x t) v, det3 (x p - x q) (x r - x t) (l.w N)] = s) := by
  obtain ⟨v, h0, hv⟩ := exists_turned (l.u x N) (l.d x N) (l.w N) ((range F.length).image N ∪ (range 8 ×ˢ range 8).image (fun p => x p.1 - x p.2) ∪
    ((range 8 ×ˢ range 8) ×ˢ range 8 ×ˢ range 8).image fun p => cross (x p.1.1 - x p.1.2) (x p.2.1 - x p.2.2))
  simp only [mem_union, mem_image, mem_product, mem_range] at hv
  refine ⟨v, h0, fun t ht s h => ?_, fun p hp q hq s h => ?_, fun p hp q hq r hr t ht s h => ?_⟩
  · exact (hv _ (.inl (.inl ⟨t, ht, rfl⟩))).trans (l.facing_sound hS hC h)
  · exact (hv _ (.inl (.inr ⟨(p, q), ⟨hp, hq⟩, rfl⟩))).trans (l.above_sound hS hC hp hq h)
  · exact (hv _ (.inr ⟨((p, q), r, t), ⟨⟨hp, hq⟩, hr, ht⟩, rfl⟩)).trans (l.slope_sound hS hC hp hq hr ht h)

omit hS hC in
theorem testBit_or_shift (A n m : ℕ) : (Nat.lor A (Nat.shiftLeft 1 n)).testBit m = (A.testBit m || decide (m = n)) := by
  show (A ||| 1 <<< n).testBit m = _
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  congr 1; simp [eq_comm]

omit hS hC in
theorem Leaf.front_sound : ∀ {n U : ℕ}, l.front F K C n = some U →
    ∀ t, (t < n → l.facing F K C t = some (if U.testBit t then 1 else -1)) ∧ (n ≤ t → U.testBit t = false)
  | 0, U, h, t => by obtain rfl := Option.some.inj h; simp
  | n + 1, U, h, t => by
    rw [Leaf.front] at h
    split at h
    · rename_i h'
      obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, h2⟩ := Leaf.front_sound hV t
      rw [testBit_or_shift]
      rcases lt_trichotomy t n with ht | rfl | ht
      · exact ⟨fun _ => by rw [h1 ht, decide_eq_false ht.ne, Bool.or_false], fun h => by omega⟩
      · exact ⟨fun _ => by rw [h', decide_eq_true rfl, Bool.or_true]; rfl, fun h => by omega⟩
      · exact ⟨fun h => by omega, fun _ => by rw [h2 ht.le, decide_eq_false ht.ne', Bool.or_false]⟩
    · rename_i h'
      obtain ⟨h1, h2⟩ := Leaf.front_sound h t
      rcases lt_trichotomy t n with ht | rfl | ht
      · exact ⟨fun _ => h1 ht, fun h => by omega⟩
      · exact ⟨fun _ => by rw [h', h2 le_rfl]; rfl, fun h => by omega⟩
      · exact ⟨fun h => by omega, fun _ => h2 ht.le⟩
    · simp at h

/-- `p` is higher than `q` for the view `v` with a tilt to `w`. -/
def Higher (x : ℕ → ℝ³) (v w : ℝ³) (p q : ℕ) : Prop :=
  ⟪x q, v⟫ < ⟪x p, v⟫ ∨ ⟪x q, v⟫ = ⟪x p, v⟫ ∧ ⟪x q, w⟫ < ⟪x p, w⟫

omit hS hC in
theorem Leaf.order_sound {v w : ℝ³} (ha : ∀ p < 8, ∀ q < 8, ∀ s, l.above F K C p q = some s → firstSign [⟪x p - x q, v⟫, ⟪x p - x q, w⟫] = s) :
    ∀ {ps : List ℕ}, (∀ p ∈ ps, p < 8) → ∀ p < 8, ∀ q < 8, (l.order F K C ps).testBit (edge p q) = true → Higher x v w p q
  | [], _ => by simp [Leaf.order]
  | r :: ps, h => by
    have hr := h r List.mem_cons_self
    have hps := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have start := Leaf.order_sound ha hps
    have edge_inj {p q p' q' : ℕ} (hq : q < 8) (hq' : q' < 8) (h : edge p q = edge p' q') : p = p' ∧ q = q' := by
      have h : 8 * p + q = 8 * p' + q' := h
      omega
    rw [Leaf.order]
    generalize l.order F K C ps = A at start
    clear h
    induction ps generalizing A with
    | nil => exact start
    | cons s ps ih =>
      have hs := hps s List.mem_cons_self
      refine ih (fun p hp => hps p (List.mem_cons_of_mem _ hp)) _ fun p hp q hq hb => ?_
      simp only [force_eq] at hb
      split at hb
      · rename_i h
        rw [testBit_or_shift, Bool.or_eq_true, decide_eq_true_iff] at hb
        rcases hb with hb | hb
        · exact start p hp q hq hb
        · obtain ⟨rfl, rfl⟩ := edge_inj hq hs hb
          rcases firstSign_pos2 (ha _ hp _ hq _ h) with h | ⟨h, h'⟩ <;> rw [inner_sub_left] at h
          · exact .inl (by linarith)
          · rw [inner_sub_left] at h'; exact .inr ⟨by linarith, by linarith⟩
      · rename_i h
        rw [testBit_or_shift, Bool.or_eq_true, decide_eq_true_iff] at hb
        rcases hb with hb | hb
        · exact start p hp q hq hb
        · obtain ⟨rfl, rfl⟩ := edge_inj hq hr hb
          rcases firstSign_pos2 (firstSign_neg (ha _ hq _ hp _ h)) with h | ⟨h, h'⟩ <;> rw [inner_sub_left] at h
          · exact .inl (by linarith)
          · rw [inner_sub_left] at h'; exact .inr ⟨by linarith, by linarith⟩
      · exact start p hp q hq hb

omit hS hC in
theorem side_sound {U p q : ℕ} (h : Leaf.side F U p q = true) : ∃ a b, a < F.length ∧ b < F.length ∧ U.testBit a = true ∧ U.testBit b = false ∧
    (face F a).has p = true ∧ (face F b).has p = true ∧ (face F a).has q = true ∧ (face F b).has q = true ∧
    ∀ r, r ≠ p → r ≠ q → (face F a).has r = false ∨ (face F b).has r = false := by
  unfold Leaf.side at h
  dsimp only at h
  split at h
  · rename_i a b ha hb
    obtain ⟨a', ha', ha⟩ := first_some ha
    obtain ⟨hac, ha⟩ := cond_some ha
    obtain rfl := Option.some.inj ha
    obtain ⟨b', hb', hb⟩ := first_some hb
    obtain ⟨hbc, hb⟩ := cond_some hb
    obtain rfl := Option.some.inj hb
    simp only [beq_bit, Bool.and_eq_true] at hac hbc
    have eq : ∀ {a b : Bool}, Bool.beq a b = true → a = b := by decide
    refine ⟨a', b', ha', hb', eq hac.2, eq hbc.2, hac.1.1, hbc.1.1, hac.1.2, hbc.1.2, fun r hp hq => ?_⟩
    have h : (face F a').mask &&& (face F b').mask = 1 <<< p ||| 1 <<< q := Nat.eq_of_beq_eq_true h
    have := congrArg (fun m => m.testBit r) h
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_false (Ne.symm hp), decide_eq_false (Ne.symm hq), Bool.or_false,
      Bool.and_eq_false_iff] at this
    simpa only [← Bool.not_eq_true, Face.has_iff] using this
  · simp at h

/-- The vertices of a face, as a set. -/
def vertices (F : List Face) (t : Fin F.length) : Finset (Fin 7) := univ.filter fun i => (face F t).has i = true

/-- **If the state shows that the leaf applies, then the solid has an inward motion.** -/
theorem Leaf.applies_sound {y : Fin 7 → ℝ³} (G : H21.S0xFac F.length (vertices F) y) (hx : ∀ i : Fin 7, x i = y i) (hN : ∀ t : Fin F.length, N t = G.N t)
    (hy : Function.Injective y) (hb : Split.NoBetween y) (h : l.applies F K C = true) : HasInwardMotion (univ.image y) := by
  unfold Leaf.applies at h
  split at h
  · simp at h
  rename_i U hU
  simp only [force_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hk, hs⟩, hd⟩, hm⟩ := h
  generalize hk' : l.outline.length = k at hk hs hd hm
  have hk : 3 ≤ k := Nat.le_of_ble_eq_true hk
  have hk0 : NeZero k := ⟨by omega⟩
  rw [Leaf.all_iff] at hs hd
  have wrap (i : ℕ) : l.vertex (i % k) = l.vertex i := by
    show l.outline.getD (i % k % l.outline.length) 0 = l.outline.getD (i % l.outline.length) 0
    rw [hk', Nat.mod_mod]
  have h7 (i : ℕ) : l.vertex i < 7 := by
    obtain ⟨a, b, -, -, -, -, h, -⟩ := side_sound (hs (i % k) (Nat.mod_lt _ (by omega)))
    rw [wrap] at h
    exact hS.lt h
  have next (i : ZMod k) (b : ℕ) : l.vertex (i + b : ZMod k).val = l.vertex (i.val + b) := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, wrap]
  let c : ZMod k → Fin 7 := fun i => ⟨l.vertex i.val, h7 _⟩
  have mem (t : Fin F.length) (i : Fin 7) : i ∈ vertices F t ↔ (face F t).has i = true := by simp [vertices]
  obtain ⟨v, hv, facing, above, slope⟩ := l.exists_view hS hC
  -- The vertices are different.
  have inj : Function.Injective c := by
    intro i j hij
    have hij : l.vertex i.val = l.vertex j.val := congrArg Fin.val hij
    have ne {i j : ℕ} (hi : i < k) (hj : j < i) : l.vertex i ≠ l.vertex j := by
      have := Leaf.all_iff.1 (hd i hi) j hj
      rw [Bool.not_eq_true'] at this
      exact Nat.ne_of_beq_eq_false this
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact absurd hij.symm (ne j.val_lt h)
    · exact ZMod.val_injective k h
    · exact absurd hij (ne i.val_lt h)
  -- The outline is the boundary between front and back.
  have cyc : H21.S0xCycOK (vertices F) c (fun t => U.testBit t) := by
    intro i
    obtain ⟨a, b, ha, hb, h1, h2, h3, h4, h5, h6, h7⟩ := side_sound (hs i.val i.val_lt)
    have hn : ((c (i + 1) : Fin 7) : ℕ) = l.vertex (Nat.succ i.val) := by
      have := next i 1
      rwa [Nat.cast_one] at this
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, h1, h2, (mem _ _).2 h3, (mem _ _).2 h4, (mem _ _).2 (by rw [hn]; exact h5), (mem _ _).2 (by rw [hn]; exact h6), fun q hq hq' => ?_⟩
    rw [mem, mem, Bool.not_eq_true, Bool.not_eq_true]
    exact h7 q (fun h => hq (Fin.ext h)) fun h => hq' (Fin.ext (h.trans hn.symm))
  have fac : ∀ t : Fin F.length, (U.testBit t = true → H21.LP3 ⟪G.N t, v⟫ ⟪G.N t, l.w N⟫ ⟪G.N t, l.w N⟫) ∧
      (U.testBit t = false → H21.LP3 (-⟪G.N t, v⟫) (-⟪G.N t, l.w N⟫) (-⟪G.N t, l.w N⟫)) := by
    intro t
    have h := facing t t.isLt _ ((l.front_sound hU t).1 t.isLt)
    rw [← hN t]
    have two {a b : ℝ} (h : firstSign [a, b] = 1) : H21.LP3 a b b := (firstSign_pos2 h).imp_right fun h => ⟨h.1, .inl h.2⟩
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · rw [show U.testBit t = true from ht] at h; exact two h
    · rw [show U.testBit t = false from ht] at h; exact two (firstSign_neg h)
  have at' (i : ZMod k) : y (c i) = x (l.vertex i.val) := (hx (c i)).symm
  split at hm
  · rw [Bool.and_eq_true] at hm
    obtain ⟨hu, hm⟩ := hm
    refine H21.s0x_lex2_rupert (k := k) (c := c) (pat := fun t => U.testBit t) (u := v) (d := l.w N) (w := l.w N) G hy inj hk cyc (hv ?_) fac ?_
    · -- The view is a direction.
      intro h0
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hu
      obtain ⟨t', -, ht⟩ := first_some ht
      have zero : ⟪l.along.grad (vec x N), vec x N (Nat.add 64 t')⟫ = 0 := by
        rw [show l.along.grad (vec x N) = 0 from h0, inner_zero_left]
      have := excluded_sound hC (s := 1) (l.along.names_sound hS (Nat.add 64 t'))
      rw [zero, mul_zero, sign_zero, show bit 0 = 1 from rfl, testBit_one] at this
      cases h : Nat.beq (Nat.land (excluded K C 1 (l.along.names F (Nat.add 64 t'))) 2) 0 <;> rw [h] at this ht
      · exact absurd this (by decide)
      · simp at ht
    · -- The heights along the outline.
      intro B b c' d hb hbc hcd hdk ⟨e1, e2, e3, e4⟩
      have hA := Leaf.all_iff.1 (Leaf.all_iff.1 (Leaf.all_iff.1 (Leaf.all_iff.1 hm B.val B.val_lt) d hdk) c' hcd) b hbc
      have not {i j : ZMod k} {p q : ℕ} (hi : l.vertex i.val = l.vertex p) (hj : l.vertex j.val = l.vertex q)
          (h : H21.LexLE (fun i => ⟪y (c i), v⟫) (fun i => ⟪y (c i), l.w N⟫) i j) :
          (l.order F K C l.outline).testBit (edge (l.vertex p) (l.vertex q)) = false := by
        by_contra hn
        have mem8 : ∀ p ∈ l.outline, p < 8 := by
          intro p hp
          obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hp
          have := h7 n
          have e : l.vertex n = l.outline[n] := by
            show l.outline.getD (n % l.outline.length) 0 = _
            rw [Nat.mod_eq_of_lt hn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]; rfl
          omega
        have hh := l.order_sound above mem8 _ ((h7 p).trans (by norm_num)) _ ((h7 q).trans (by norm_num)) (Bool.not_eq_false _ |>.mp hn)
        have hi' : y (c i) = x (l.vertex p) := by rw [← hi]; exact (hx (c i)).symm
        have hj' : y (c j) = x (l.vertex q) := by rw [← hj]; exact (hx (c j)).symm
        unfold H21.LexLE at h
        simp only [hi', hj'] at h
        rcases hh with hh | ⟨hh, hh'⟩ <;> rcases h with h | ⟨h, h'⟩ <;> linarith
      simp only [beq_bit, Bool.or_eq_true] at hA
      have n1 := not (next B b) (rfl : l.vertex B.val = _) e1
      have n2 := not (next B b) (next B c') e2
      have n3 := not (next B d) (rfl : l.vertex B.val = _) e3
      have n4 := not (next B d) (next B c') e4
      rcases hA with (((h | h) | h) | h) | h
      · exact hb.ne' (Nat.eq_of_beq_eq_true h)
      · exact absurd h (by rw [show Nat.add B.val b = B.val + b from rfl, n1]; decide)
      · exact absurd h (by rw [show Nat.add B.val b = B.val + b from rfl, show Nat.add B.val c' = B.val + c' from rfl, n2]; decide)
      · exact absurd h (by rw [show Nat.add B.val d = B.val + d from rfl, n3]; decide)
      · exact absurd h (by rw [show Nat.add B.val d = B.val + d from rfl, show Nat.add B.val c' = B.val + c' from rfl, n4]; decide)
  · rename_i h0
    simp only [Leaf.rises, Bool.and_eq_true, Bool.not_eq_true'] at hm
    obtain ⟨⟨⟨⟨ha, hc⟩, hca⟩, hca'⟩, hr⟩ := hm
    have ha := blt_iff.1 ha
    have hc := blt_iff.1 hc
    generalize l.splitSide = a at *
    generalize l.splitCorner = e at *
    have va : (a : ZMod k).val = a := ZMod.val_cast_of_lt ha
    have ve : (e : ZMod k).val = e := ZMod.val_cast_of_lt hc
    have succ (i : ZMod k) : (i + 1).val = Nat.mod (Nat.succ i.val) k := by
      rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]; rfl
    refine Split.split_lex2_rupert (k := k) (c := c) (pat := fun t => U.testBit t) (u := v) (d := l.w N) (w := l.w N) G hy hb inj hk cyc fac
      (a : ZMod k) (e : ZMod k) (l.splitSign : ℝ) ?_ ?_ ?_
    · intro h; rw [← va, ← h, ve] at hca; simp at hca
    · intro h
      have := congrArg ZMod.val h
      rw [succ, va, ve] at this
      rw [← this] at hca'; simp at hca'
    · intro i j hi hj hje
      have hr := Leaf.all_iff.1 hr i.val i.val_lt
      have hia : Nat.beq i.val a = false := by
        rw [Bool.eq_false_iff]; intro h
        exact hi (ZMod.val_injective k (by rw [va]; exact Nat.eq_of_beq_eq_true h))
      rw [hia, Bool.false_or] at hr
      split at hr
      swap
      · simp at hr
      rename_i r hsl
      have h8 (n : ℕ) : l.vertex n < 8 := (h7 n).trans (by norm_num)
      have sl := slope _ (h8 _) _ (h8 _) _ (h8 _) _ (h8 _) _ hsl
      rw [Bool.and_eq_true] at hr
      have row {n : ℕ} (hn : Nat.mod n k = j.val) (h : (Nat.beq (Nat.mod n k) e || match l.above F K C (l.vertex n) (l.vertex e) with
          | some s => match s * r * l.splitSign with
            | 1 => true
            | _ => false
          | none => false) = true) : ∃ s, l.above F K C (l.vertex j.val) (l.vertex e) = some s ∧ s * r * l.splitSign = 1 := by
        have hne : Nat.beq (Nat.mod n k) e = false := by
          rw [Bool.eq_false_iff]; intro h
          exact hje (ZMod.val_injective k (by rw [ve, ← hn]; exact Nat.eq_of_beq_eq_true h))
        rw [hne, Bool.false_or, ← wrap n, show n % k = j.val from hn] at h
        split at h
        · rename_i s hs
          refine ⟨s, hs, ?_⟩
          split at h
          · assumption
          · simp at h
        · simp at h
      obtain ⟨s, hab, hsr⟩ : ∃ s, l.above F K C (l.vertex j.val) (l.vertex e) = some s ∧ s * r * l.splitSign = 1 := by
        rcases hj with rfl | rfl
        · exact row (Nat.mod_eq_of_lt j.val_lt) hr.1
        · exact row (succ i).symm hr.2
      have ab := above _ (h8 _) _ (h8 _) _ hab
      refine ⟨(s : ℝ), ?_, ?_⟩ <;> dsimp only
      · rw [at' j, at' e, ve]
        cases s with
        | zero => rw [show SignType.zero = 0 from rfl, zero_mul, zero_mul] at hsr; exact absurd hsr (by decide)
        | pos => simpa [H21.h21b_LP] using firstSign_pos2 ab
        | neg => simpa [H21.h21b_LP] using firstSign_pos2 (firstSign_neg ab)
      · have e1 : y (c (i + 1)) = x (l.vertex (Nat.succ i.val)) := by rw [at', succ]; exact congrArg x (wrap _)
        have e2 : y (c ((a : ZMod k) + 1)) = x (l.vertex (Nat.succ a)) := by rw [at', succ, va]; exact congrArg x (wrap _)
        have e3 (a b c : ℝ³) : Split.det3 a b c = det3 a b c := by rw [Split.det3_eq_inner_cross]; rfl
        rw [e1, e2, at' i, at' a, va, e3, e3]
        have pos {a b : ℝ} (h : firstSign [a, b] = r) : H21.h21b_LP ((l.splitSign : ℝ) * s * a) ((l.splitSign : ℝ) * s * b) := by
          generalize l.splitSign = o at hsr
          rcases (by revert hsr; cases s <;> cases r <;> cases o <;> decide : r = 1 ∧ o * s = 1 ∨ r = -1 ∧ o * s = -1) with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
          · have hs : (o : ℝ) * s = 1 := by rw [← SignType.coe_mul, hs, SignType.coe_one]
            simpa [hs, H21.h21b_LP] using firstSign_pos2 h
          · have hs : (o : ℝ) * s = -1 := by rw [← SignType.coe_mul, hs, SignType.coe_neg, SignType.coe_one]
            simpa [hs, H21.h21b_LP] using firstSign_pos2 (firstSign_neg h)
        exact pos sl

end

end Minimality.SignCore
