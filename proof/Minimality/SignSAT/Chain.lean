module
public import Minimality.SignSAT.Orient

@[expose] public section

/-!
# The shared SAT bridge (10): all orientations from one bracket

The orientation of three vertices of a facet and the bracket of four vertices determine each other
(`brk_fwd`, `brk_rev`).  So the sign of one bracket, the chirality, gives every entry of `Shape.oriTab`.
A type supplies the order of the steps as a list; `chainOK` runs it and compares the result with
`Shape.oriTab`, and `oriOK_of_chain` turns this check, one `decide +kernel`, into `OriOK`.
-/

set_option autoImplicit false
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
open scoped RealInnerProductSpace
namespace Minimality.SignSAT
open Minimality.H29.SAT
variable [Shape]

/-- The 24 orderings of four points, with the sign of the permutation. -/
def perms4 (a b c d : Nat) : List ((Nat × Nat × Nat × Nat) × Int) :=
  [((a,b,c,d),1), ((a,c,d,b),1), ((a,d,b,c),1), ((a,c,b,d),-1), ((a,b,d,c),-1), ((a,d,c,b),-1),
   ((b,a,d,c),1), ((b,c,a,d),1), ((b,d,c,a),1), ((b,a,c,d),-1), ((b,c,d,a),-1), ((b,d,a,c),-1),
   ((c,a,b,d),1), ((c,b,d,a),1), ((c,d,a,b),1), ((c,a,d,b),-1), ((c,b,a,d),-1), ((c,d,b,a),-1),
   ((d,a,c,b),1), ((d,b,a,c),1), ((d,c,b,a),1), ((d,a,b,c),-1), ((d,b,c,a),-1), ((d,c,a,b),-1)]

/-- A bracket changes by the sign of the permutation. -/
private theorem perms4_sound (g : Geo) (a b c d : Nat) :
    ∀ k ∈ perms4 a b c d, Bq g a b c d = (k.2 : ℝ) * Bq g k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 := by
  have h1 : ∀ a b c d, Bq g a b c d = -Bq g b a c d := fun a b c d => by bq_eq
  have h2 : ∀ a b c d, Bq g a b c d = -Bq g a c b d := fun a b c d => by bq_eq
  have h3 : ∀ a b c d, Bq g a b c d = -Bq g a b d c := fun a b c d => by bq_eq
  intro k hk
  simp only [perms4, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> push_cast <;>
    linarith [h1 a b c d, h2 a b c d, h3 a b c d, h1 a b d c, h1 a c b d, h2 b a c d, h2 b a d c, h3 a c b d, h3 b a c d,
      h3 b c a d, h3 b d a c, h2 a b d c, h2 a d b c, h3 a d b c, h1 a c d b, h1 a d b c, h1 a d c b, h2 a c d b, h2 b c d a,
      h1 b c a d, h1 b c d a, h1 b d a c, h1 b d c a, h1 c d a b, h1 c d b a, h2 c a b d, h2 c a d b, h2 d a b c, h2 d a c b,
      h3 c a b d, h3 c b a d, h3 d a b c, h3 c d a b, h2 c b d a, h2 d b c a]

/-- A known sign: `(true, (a, b, c, d), s)` says `0 < s * [abcd]`, `(false, (T, p, q, r), s)` the same for the
orientation of `p q r` in the facet `T`. -/
abbrev Fact := Bool × (Nat × Nat × Nat × Nat) × Int

/-- What a fact says. -/
def Fact.Holds (g : Geo) (f : Fact) : Prop :=
  0 < (f.2.2 : ℝ) * (if f.1 then Bq g f.2.1.1 f.2.1.2.1 f.2.1.2.2.1 f.2.1.2.2.2
    else Ar g f.2.1.1 f.2.1.2.1 f.2.1.2.2.1 f.2.1.2.2.2)

private theorem holds_bq (g : Geo) (a b c d : Nat) (s : Int) :
    Fact.Holds g (true, (a, b, c, d), s) ↔ 0 < (s : ℝ) * Bq g a b c d := by simp [Fact.Holds]
private theorem holds_ar (g : Geo) (T p q r : Nat) (s : Int) :
    Fact.Holds g (false, (T, p, q, r), s) ↔ 0 < (s : ℝ) * Ar g T p q r := by simp [Fact.Holds]

/-- The known sign of the bracket `a b c d`, in any order; `0` if there is none. -/
def bqSign (L : List Fact) (a b c d : Nat) : Int :=
  ((perms4 a b c d).findSome? fun k => (L.find? fun f => f.1 && f.2.1 == k.1).map fun f => k.2 * f.2.2).getD 0

/-- The known sign of an orientation; `0` if there is none. -/
def arSign (L : List Fact) (t : Nat × Nat × Nat × Nat) : Int :=
  ((L.find? fun f => !f.1 && f.2.1 == t).map fun f => f.2.2).getD 0

/-- One step `(T, p, q, r, s)`, with `p q r` in the facet `T` and `s` off it: the orientation from the bracket `p q r s`
if that is known, else the bracket from the orientation. -/
def chainStep (L : List Fact) (e : Nat × Nat × Nat × Nat × Nat) : List Fact :=
  let (T, p, q, r, s) := e
  if inF T p && inF T q && inF T r && !inF T s && Nat.blt s 7 then
    (if bqSign L p q r s ≠ 0 then (false, (T, p, q, r), -bqSign L p q r s) :: L
     else if arSign L (T, p, q, r) ≠ 0 then (true, (p, q, r, s), -arSign L (T, p, q, r)) :: L else L)
  else L

/-- The steps, started from `0 < [abcd]`, give the whole table of orientations. -/
def chainOK (c : Nat × Nat × Nat × Nat) (st : List (Nat × Nat × Nat × Nat × Nat)) : Bool :=
  let L := st.foldl chainStep [(true, c, 1)]
  Shape.oriTab.all fun e => decide (e.2 ≠ 0) && arSign L e.1 == e.2

private theorem bqSign_sound {g : Geo} {L : List Fact} (hL : ∀ f ∈ L, Fact.Holds g f) {a b c d : Nat}
    (h : bqSign L a b c d ≠ 0) : 0 < (bqSign L a b c d : ℝ) * Bq g a b c d := by
  unfold bqSign at h ⊢
  cases hk : (perms4 a b c d).findSome? fun k => (L.find? fun f => f.1 && f.2.1 == k.1).map fun f => k.2 * f.2.2 with
  | none => simp [hk] at h
  | some v =>
    obtain ⟨k, hkm, hkv⟩ := List.exists_of_findSome?_eq_some hk
    cases hf : L.find? fun f => f.1 && f.2.1 == k.1 with
    | none => simp [hf] at hkv
    | some f =>
      rw [hf] at hkv
      simp only [Option.map_some, Option.some.injEq] at hkv
      have hfp := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hfp
      have hh := hL f (List.mem_of_find?_eq_some hf)
      unfold Fact.Holds at hh
      rw [hfp.1, hfp.2] at hh
      simp only [ite_true] at hh
      have hs := perms4_sound g a b c d k hkm
      have hk1 : (k.2 : ℝ) * k.2 = 1 := by
        simp only [perms4, List.mem_cons, List.not_mem_nil, or_false] at hkm
        rcases hkm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      simp only [Option.getD_some, ← hkv]
      push_cast
      rw [hs]
      calc (0 : ℝ) < f.2.2 * Bq g k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2 := hh
        _ = ((k.2 : ℝ) * k.2) * (f.2.2 * Bq g k.1.1 k.1.2.1 k.1.2.2.1 k.1.2.2.2) := by rw [hk1, one_mul]
        _ = _ := by ring

private theorem arSign_sound {g : Geo} {L : List Fact} (hL : ∀ f ∈ L, Fact.Holds g f) {t : Nat × Nat × Nat × Nat}
    (h : arSign L t ≠ 0) : 0 < (arSign L t : ℝ) * Ar g t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  unfold arSign at h ⊢
  cases hf : L.find? fun f => !f.1 && f.2.1 == t with
  | none => simp [hf] at h
  | some f =>
    have hfp := List.find?_some hf
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hfp
    have hh := hL f (List.mem_of_find?_eq_some hf)
    unfold Fact.Holds at hh
    rw [hfp.1, hfp.2] at hh
    simpa using hh

variable [ShapeOK]

private theorem chainStep_sound {g : Geo} (hF : FacOK g) {L : List Fact} (hL : ∀ f ∈ L, Fact.Holds g f)
    (e : Nat × Nat × Nat × Nat × Nat) : ∀ f ∈ chainStep L e, Fact.Holds g f := by
  obtain ⟨T, p, q, r, s⟩ := e
  unfold chainStep
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨hp, hq⟩, hr⟩, hs⟩, hs7⟩ := h
    split
    · rename_i h1
      have h2 := bqSign_sound hL h1
      generalize bqSign L p q r s = v at h2 ⊢
      have h3 := brk_rev hF T p q r s hp hq hr hs7 hs _ h2
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rw [holds_ar, Int.cast_neg]; exact h3
      · exact hL f hf
    · split
      · rename_i h1
        have h2 := arSign_sound hL h1
        generalize arSign L (T, p, q, r) = v at h2 ⊢
        have h3 := brk_fwd hF T p q r s hp hq hr hs7 hs _ h2
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hf
        · rw [holds_bq, Int.cast_neg]; exact h3
        · exact hL f hf
      · exact hL
  · exact hL

/-- **All orientations from the chirality** `0 < [abcd]`, by a checked list of steps. -/
theorem oriOK_of_chain {g : Geo} (hF : FacOK g) {c : Nat × Nat × Nat × Nat} {st : List (Nat × Nat × Nat × Nat × Nat)}
    (h : chainOK c st = true) (hc : 0 < Bq g c.1 c.2.1 c.2.2.1 c.2.2.2) : OriOK g := by
  have key : ∀ (st : List (Nat × Nat × Nat × Nat × Nat)) (L : List Fact), (∀ f ∈ L, Fact.Holds g f) →
      ∀ f ∈ st.foldl chainStep L, Fact.Holds g f := by
    intro st
    induction st with
    | nil => exact fun L hL => hL
    | cons e st ih => exact fun L hL => ih _ (chainStep_sound hF hL e)
  have hL := key st [(true, c, 1)] (by
    intro f hf
    rw [List.mem_singleton] at hf
    subst hf
    rw [holds_bq, Int.cast_one, one_mul]; exact hc)
  unfold chainOK at h
  intro e he
  have h1 := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  have := arSign_sound hL (t := e.1) (by rw [h1.2]; exact h1.1)
  rw [h1.2] at this
  exact perms6_sound g e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 e.2 this

/-- Four points are not coplanar if three facets through the first one separate the others in triangular form. -/
def freeOK (c : Nat × Nat × Nat × Nat) (t : Nat × Nat × Nat) : Bool :=
  let (a, i, j, k) := c
  let (T, U, V) := t
  inF T a && inF U a && inF V a && !inF T i && inF T j && inF T k && !inF U j && inF U k && !inF V k &&
    Nat.blt i 7 && Nat.blt j 7 && Nat.blt k 7

/-- **The chirality bracket is not zero.** -/
theorem bq_ne_of_free {g : Geo} (hF : FacOK g) {c : Nat × Nat × Nat × Nat} {t : Nat × Nat × Nat}
    (h : freeOK c t = true) : Bq g c.1 c.2.1 c.2.2.1 c.2.2.2 ≠ 0 := by
  obtain ⟨a, i, j, k⟩ := c
  obtain ⟨T, U, V⟩ := t
  simp only [freeOK, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hT, hU⟩, hV⟩, hTi⟩, hTj⟩, hTk⟩, hUj⟩, hUk⟩, hVk⟩, hi⟩, hj⟩, hk⟩ := h
  have p1 := hF.pos T a i hi hT hTi
  have p2 := hF.pos U a j hj hU hUj
  have p3 := hF.pos V a k hk hV hVk
  have z1 := hF.zero T a j hT hTj
  have z2 := hF.zero T a k hT hTk
  have z3 := hF.zero U a k hU hUk
  intro h0
  have gram : Bq g a i j k * det3 (g.N T) (g.N U) (g.N V) =
      -(⟪g.N T, g.x a - g.x i⟫ * (⟪g.N U, g.x a - g.x j⟫ * ⟪g.N V, g.x a - g.x k⟫ -
          ⟪g.N U, g.x a - g.x k⟫ * ⟪g.N V, g.x a - g.x j⟫)
        - ⟪g.N T, g.x a - g.x j⟫ * (⟪g.N U, g.x a - g.x i⟫ * ⟪g.N V, g.x a - g.x k⟫ -
          ⟪g.N U, g.x a - g.x k⟫ * ⟪g.N V, g.x a - g.x i⟫)
        + ⟪g.N T, g.x a - g.x k⟫ * (⟪g.N U, g.x a - g.x i⟫ * ⟪g.N V, g.x a - g.x j⟫ -
          ⟪g.N U, g.x a - g.x j⟫ * ⟪g.N V, g.x a - g.x i⟫)) := by
    simp only [Bq, det3_expand, inn3, PiLp.sub_apply]; ring
  have h0' : Bq g a i j k = 0 := h0
  rw [h0', z1, z2, z3] at gram
  have := mul_pos p1 (mul_pos p2 p3)
  linarith

end Minimality.SignSAT
