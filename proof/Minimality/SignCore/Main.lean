module

public import Minimality.SevenTypes
public import Minimality.Type29SAT.Mir
public import Minimality.SignCore.Check

@[expose] public section

/-!
# Sign cores (7): from a core to the theorem about a type

A realization of the faces of a type gives vertices and normals, but not the orientation of the faces. If two faces meet in an edge, then one of them determines the orientation of the
other, so one triangle determines everything (`orient`). The two possibilities are mirror images. So one core proves that every solid of the type has an inward motion
(`hasInwardMotion_of_core`).
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset

namespace Minimality.SignCore

/-- The face with these vertices, counterclockwise from outside. -/
def Face.ofCycle (c : List ℕ) : Face where
  mask := c.foldl (fun m p => Nat.lor m (Nat.shiftLeft 1 p)) 0
  places := (c.foldl (fun (m, i) p => (Nat.lor m (put i p), Nat.succ i)) (0, 0)).1

/-- Every face has a vertex and lacks one, and any two vertices are separated by a face. -/
def WellFormed (F : List Face) : Prop :=
  (∀ t < F.length, (face F t).mask < 128 ∧ ∃ a < 7, ∃ b < 7, (face F t).has a = true ∧ (face F t).has b = false) ∧
    ∀ a < 7, ∀ b < 7, a ≠ b → ∃ t < F.length, (face F t).has a = true ∧ (face F t).has b = false

instance (F : List Face) : Decidable (WellFormed F) := by unfold WellFormed; infer_instance

/-! ### Orientations -/

/-- The place of the triangle `a b c` of the face `t` in a set of triangles. -/
def place (t a b c : ℕ) : ℕ := 128 * t + (1 <<< a ||| (1 <<< b ||| 1 <<< c))

/-- A step `(t, a, b, c, s, d)`: the triangle `a b c` of the face `t` determines the orientation of the triangle `a b d` of the face `s`, since the faces meet in the edge `a b`. -/
structure Step where
  (t a b c s d : ℕ)

def Step.ok (F : List Face) (e : Step) : Bool :=
  (face F e.t).has e.a && (face F e.t).has e.b && (face F e.t).has e.c && !(face F e.t).has e.d && (face F e.s).has e.a && (face F e.s).has e.b &&
    (face F e.s).has e.d && !(face F e.s).has e.c && e.a != e.b && (face F e.t).turn e.a e.b e.c != 0 && (face F e.s).turn e.a e.b e.d == -(face F e.t).turn e.a e.b e.c

/-- The triangles whose orientation follows from those in the set `A`. -/
def orient (F : List Face) : List Step → ℕ → ℕ
  | [], A => A
  | e :: es, A => orient F es (bif e.ok F && A.testBit (place e.t e.a e.b e.c) then A ||| 1 <<< place e.s e.a e.b e.d else A)

/-- The steps, from the first triangle on, give the orientation of all triangles. -/
def Oriented (F : List Face) : List Step → Prop
  | [] => False
  | e :: es => e.ok F = true ∧ ∀ t < F.length, ∀ a < 7, ∀ b < 7, ∀ c < 7,
      (a != b && a != c && b != c && (face F t).has a && (face F t).has b && (face F t).has c) = true →
      (orient F (e :: es) (1 <<< place e.t e.a e.b e.c)).testBit (place t a b c) = true

instance (F : List Face) (es : List Step) : Decidable (Oriented F es) :=
  match es with
  | [] => isFalse id
  | _ :: _ => inferInstanceAs (Decidable (_ ∧ _))

theorem turn_swap (f : Face) (a b c : ℕ) : f.turn b a c = -f.turn a b c := by
  have key : ∀ i < 8, ∀ j < 8, ∀ k < 8,
      (bif Nat.beq j i || Nat.beq i k || Nat.beq j k then 0 else bif xor (Nat.blt j i) (xor (Nat.blt i k) (Nat.blt k j)) then -1 else 1 : SignType) =
        -(bif Nat.beq i j || Nat.beq j k || Nat.beq i k then 0 else bif xor (Nat.blt i j) (xor (Nat.blt j k) (Nat.blt k i)) then -1 else 1 : SignType) := by
    decide +kernel
  simp only [Face.turn, force_eq]
  exact key _ (at3_lt _ _) _ (at3_lt _ _) _ (at3_lt _ _)

theorem turn_swap' (f : Face) (a b c : ℕ) : f.turn a c b = -f.turn a b c := by
  have key : ∀ i < 8, ∀ j < 8, ∀ k < 8,
      (bif Nat.beq i k || Nat.beq k j || Nat.beq i j then 0 else bif xor (Nat.blt i k) (xor (Nat.blt k j) (Nat.blt j i)) then -1 else 1 : SignType) =
        -(bif Nat.beq i j || Nat.beq j k || Nat.beq i k then 0 else bif xor (Nat.blt i j) (xor (Nat.blt j k) (Nat.blt k i)) then -1 else 1 : SignType) := by
    decide +kernel
  simp only [Face.turn, force_eq]
  exact key _ (at3_lt _ _) _ (at3_lt _ _) _ (at3_lt _ _)

/-- The real orientation. -/
noncomputable def realTurn (x N : ℕ → ℝ³) (t a b c : ℕ) : SignType := SignType.sign (det3 (x a - x b) (x a - x c) (N t))

theorem realTurn_swap (x N : ℕ → ℝ³) (t a b c : ℕ) : realTurn x N t b a c = -realTurn x N t a b c := by
  rw [realTurn, realTurn, ← Left.sign_neg]; congr 1; simp only [det3_expand, PiLp.sub_apply]; ring

theorem realTurn_swap' (x N : ℕ → ℝ³) (t a b c : ℕ) : realTurn x N t a c b = -realTurn x N t a b c := by
  rw [realTurn, realTurn, ← Left.sign_neg]; congr 1; simp only [det3_expand, PiLp.sub_apply]; ring

/-- Two triangles at the same place are the same up to the order of the vertices. -/
theorem place_eq {P : ℕ → ℕ → ℕ → Prop} (h1 : ∀ a b c, P a b c → P b a c) (h2 : ∀ a b c, P a b c → P a c b) {t s a b c a' b' c' : ℕ} (ha : a < 7) (hb : b < 7) (hc : c < 7)
    (ha' : a' < 7) (hb' : b' < 7) (hc' : c' < 7) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h : place t a b c = place s a' b' c') : t = s ∧ (P a' b' c' → P a b c) := by
  have lt {p q r : ℕ} (hp : p < 7) (hq : q < 7) (hr : r < 7) : 1 <<< p ||| (1 <<< q ||| 1 <<< r) < 128 := by
    have one {p : ℕ} (hp : p < 7) : 1 <<< p < 2 ^ 7 := by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) hp
    exact Nat.or_lt_two_pow (one hp) (Nat.or_lt_two_pow (one hq) (one hr))
  have l1 := lt ha hb hc
  have l2 := lt ha' hb' hc'
  unfold place at h
  have hts : t = s := by omega
  have h : 1 <<< a ||| (1 <<< b ||| 1 <<< c) = 1 <<< a' ||| (1 <<< b' ||| 1 <<< c') := by omega
  refine ⟨hts, fun hP => ?_⟩
  have mem (p : ℕ) : (a = p ∨ b = p ∨ c = p) ↔ (a' = p ∨ b' = p ∨ c' = p) := by
    have := congrArg (fun n => n.testBit p = true) h
    simpa only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff, eq_iff_iff] using this
  have ma := (mem a).1 (.inl rfl)
  have mb := (mem b).1 (.inr (.inl rfl))
  have mc := (mem c).1 (.inr (.inr rfl))
  rcases ma with rfl | rfl | rfl <;> rcases mb with rfl | rfl | rfl <;> rcases mc with rfl | rfl | rfl <;>
    first
    | contradiction
    | exact hP
    | exact h1 _ _ _ hP
    | exact h2 _ _ _ hP
    | exact h1 _ _ _ (h2 _ _ _ hP)
    | exact h2 _ _ _ (h1 _ _ _ hP)
    | exact h1 _ _ _ (h2 _ _ _ (h1 _ _ _ hP))

/-! ### The solid -/

/-- The first seven values, and then zero. -/
noncomputable def extend {n : ℕ} (y : Fin n → ℝ³) (i : ℕ) : ℝ³ := if h : i < n then y ⟨i, h⟩ else 0

theorem extend_fin {n : ℕ} (y : Fin n → ℝ³) (i : Fin n) : extend y i = y i := by rw [extend, dite_eq_left i.isLt]

section
variable {F : List Face} {y : Fin 7 → ℝ³} (hF : WellFormed F) (G : H21.S0xFac F.length (vertices F) y)

theorem face_lt {t a : ℕ} (h : (face F t).has a = true) : t < F.length := by
  by_contra hn
  rw [face, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hn)] at h
  simp [Face.has] at h

theorem mem_vertices {t : Fin F.length} {i : Fin 7} : i ∈ vertices F t ↔ (face F t).has i = true := by simp [vertices]

include hF

theorem has_lt {t a : ℕ} (h : (face F t).has a = true) : a < 7 := by
  have hm := (hF.1 t (face_lt h)).1
  by_contra hn
  have := Nat.testBit_lt_two_pow (x := (face F t).mask) (i := a) (hm.trans_le (Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.1 hn)))
  rw [Face.has_iff.1 h] at this; exact absurd this (by decide)

theorem plane_of_fac {t a b : ℕ} (ha : (face F t).has a = true) (hb : (face F t).has b = true) : ⟪extend G.N t, extend y a - extend y b⟫ = 0 := by
  have e1 := extend_fin G.N ⟨t, face_lt ha⟩
  have e2 := extend_fin y ⟨a, has_lt hF ha⟩
  have e3 := extend_fin y ⟨b, has_lt hF hb⟩
  simp only at e1 e2 e3
  rw [e1, e2, e3, G.inner_sub, G.zero _ _ (mem_vertices.2 ha), G.zero _ _ (mem_vertices.2 hb), sub_zero]

theorem above_of_fac {t a b : ℕ} (ha : (face F t).has a = true) (hb : (face F t).has b = false) (hb7 : b < 7) :
    0 < ⟪extend G.N t, extend y a - extend y b⟫ := by
  have e1 := extend_fin G.N ⟨t, face_lt ha⟩
  have e2 := extend_fin y ⟨a, has_lt hF ha⟩
  have e3 := extend_fin y ⟨b, hb7⟩
  simp only at e1 e2 e3
  have := G.neg ⟨t, face_lt ha⟩ ⟨b, hb7⟩ (by rw [mem_vertices, hb]; decide)
  rw [e1, e2, e3, G.inner_sub, G.zero _ _ (mem_vertices.2 ha)]; linarith

include G in
theorem injective_of_fac : Function.Injective y := by
  intro i j hij
  by_contra hne
  obtain ⟨t, -, h1, h2⟩ := hF.2 i i.isLt j j.isLt fun h => hne (Fin.ext h)
  have := above_of_fac hF G h1 h2 j.isLt
  rw [extend_fin, extend_fin, hij, sub_self, inner_zero_right] at this
  exact lt_irrefl _ this

/-- What a step says about the real orientations. -/
theorem step_sound {e : Step} (h : e.ok F = true) :
    realTurn (extend y) (extend G.N) e.t e.a e.b e.c ≠ 0 ∧ realTurn (extend y) (extend G.N) e.s e.a e.b e.d = -realTurn (extend y) (extend G.N) e.t e.a e.b e.c := by
  simp only [Step.ok, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ta, tb⟩, tc⟩, td⟩, sa⟩, sb⟩, sd⟩, sc⟩, hab⟩, -⟩, -⟩ := h
  have hne : extend y e.a - extend y e.b ≠ 0 := by
    have e2 := extend_fin y ⟨e.a, has_lt hF ta⟩
    have e3 := extend_fin y ⟨e.b, has_lt hF tb⟩
    simp only at e2 e3
    rw [e2, e3]
    have hab : e.a ≠ e.b := by simpa using hab
    exact sub_ne_zero.2 fun h => hab (congrArg Fin.val (injective_of_fac hF G h))
  have p1 := plane_of_fac hF G ta tb
  have p2 := plane_of_fac hF G ta tc
  have p3 := plane_of_fac hF G sa sb
  have p4 := plane_of_fac hF G sa sd
  have q1 := above_of_fac hF G ta td (has_lt hF sd)
  have q2 := above_of_fac hF G sa sc (has_lt hF tc)
  have nt : 0 < ⟪extend G.N e.t, extend G.N e.t⟫ := real_inner_self_pos.2 fun h => by rw [h, inner_zero_left] at q1; exact lt_irrefl _ q1
  have ns : 0 < ⟪extend G.N e.s, extend G.N e.s⟫ := real_inner_self_pos.2 fun h => by rw [h, inner_zero_left] at q2; exact lt_irrefl _ q2
  constructor
  · intro h0
    have h0 := sign_eq_zero_iff.1 h0
    have key := det3_mul_det3 (extend G.N e.t) (extend G.N e.s) (extend y e.a - extend y e.b) (extend y e.a - extend y e.b) (extend y e.a - extend y e.c) (extend G.N e.t)
    rw [h0, p1, p2, p3] at key
    have := mul_pos (mul_pos nt q2) (real_inner_self_pos.2 hne)
    linarith only [key, this]
  · have k1 := sign_of_mul_eq nt (det3_of_orth p1 p2 (extend y e.a - extend y e.d))
    have k2 := sign_of_mul_eq ns (det3_of_orth p3 p4 (extend y e.a - extend y e.c))
    rw [sign_pos q1, mul_one] at k1
    rw [sign_pos q2, mul_one] at k2
    rw [realTurn, realTurn, ← k1, ← k2, ← Left.sign_neg]
    congr 1; simp only [det3_expand]; ring

/-- **The orientations are right or all wrong**, as the first of them. -/
theorem orient_sound {e : Step} {es : List Step} (h : Oriented F (e :: es))
    (h0 : realTurn (extend y) (extend G.N) e.t e.a e.b e.c = (face F e.t).turn e.a e.b e.c) {t a b c : ℕ}
    (ha : (face F t).has a = true) (hb : (face F t).has b = true) (hc : (face F t).has c = true) :
    realTurn (extend y) (extend G.N) t a b c = (face F t).turn a b c := by
  let P (t a b c : ℕ) : Prop := realTurn (extend y) (extend G.N) t a b c = (face F t).turn a b c
  have P1 (t a b c : ℕ) (h : P t a b c) : P t b a c := by show _ = _; rw [realTurn_swap, turn_swap, h]
  have P2 (t a b c : ℕ) (h : P t a b c) : P t a c b := by show _ = _; rw [realTurn_swap', turn_swap', h]
  let Good (A : ℕ) : Prop := ∀ t a b c, a < 7 → b < 7 → c < 7 → a ≠ b → a ≠ c → b ≠ c → A.testBit (place t a b c) = true → P t a b c
  have run : ∀ (es : List Step) (A : ℕ), Good A → Good (orient F es A) := by
    intro es
    induction es with
    | nil => exact fun A hA => hA
    | cons e es ih =>
      intro A hA
      refine ih _ ?_
      cases hc : e.ok F && A.testBit (place e.t e.a e.b e.c)
      · exact hA
      intro t a b c ha hb hc' hab hac hbc hbit
      rw [Bool.cond_true, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff] at hbit
      rcases hbit with hbit | hbit
      · exact hA t a b c ha hb hc' hab hac hbc hbit
      rw [Bool.and_eq_true] at hc
      have hs := step_sound hF G hc.1
      have hok := hc.1
      simp only [Step.ok, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ta, tb⟩, tc⟩, td⟩, sa⟩, sb⟩, sd⟩, sc⟩, eab⟩, -⟩, eq⟩ := hok
      have ne {p q : ℕ} {f : Face} (hp : f.has p = true) (hq : f.has q = false) : p ≠ q := by rintro rfl; rw [hp] at hq; exact absurd hq (by decide)
      have hP := hA e.t e.a e.b e.c (has_lt hF ta) (has_lt hF tb) (has_lt hF tc) eab (ne sa sc) (ne sb sc) hc.2
      obtain ⟨rfl, hh⟩ := place_eq (P1 t) (P2 t) ha hb hc' (has_lt hF sa) (has_lt hF sb) (has_lt hF sd) hab hac hbc hbit.symm
      refine hh ?_
      show _ = _
      rw [hs.2, eq, hP]
  have hok := h.1
  have first : Good (1 <<< place e.t e.a e.b e.c) := by
    intro t a b c ha hb hc hab hac hbc hbit
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_iff] at hbit
    simp only [Step.ok, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ta, tb⟩, tc⟩, td⟩, sa⟩, sb⟩, sd⟩, sc⟩, eab⟩, -⟩, eq⟩ := hok
    obtain ⟨rfl, hh⟩ := place_eq (P1 t) (P2 t) ha hb hc (has_lt hF ta) (has_lt hF tb) (has_lt hF tc) hab hac hbc hbit.symm
    exact hh h0
  -- Triangles with two equal vertices have no orientation.
  have flat {t a b c : ℕ} (h : a = b ∨ a = c ∨ b = c) : P t a b c := by
    have self (s : SignType) (h : s = -s) : s = 0 := by revert h; cases s <;> decide
    show _ = _
    rcases h with rfl | rfl | rfl
    · rw [self _ (realTurn_swap _ _ _ _ _ _), self _ (turn_swap _ _ _ _)]
    · rw [← neg_inj, ← realTurn_swap', ← turn_swap', self _ (realTurn_swap _ _ _ _ _ _), self _ (turn_swap _ _ _ _)]
    · rw [self _ (realTurn_swap' _ _ _ _ _ _), self _ (turn_swap' _ _ _ _)]
  by_cases hd : a = b ∨ a = c ∨ b = c
  · exact flat hd
  · push Not at hd
    have h7 {a : ℕ} (h : (face F t).has a = true) := has_lt hF h
    exact run _ _ first t a b c (h7 ha) (h7 hb) (h7 hc) hd.1 hd.2.1 hd.2.2
      (h.2 t (face_lt ha) a (h7 ha) b (h7 hb) c (h7 hc) (by simp [hd, ha, hb, hc]))

/-- A realization with the right orientation is a solid. -/
theorem solid_of_fac {e : Step} {es : List Step} (h : Oriented F (e :: es))
    (h0 : realTurn (extend y) (extend G.N) e.t e.a e.b e.c = (face F e.t).turn e.a e.b e.c) : Solid F (extend y) (extend G.N) where
  lt := has_lt hF
  plane := plane_of_fac hF G
  above := above_of_fac hF G
  turn := orient_sound hF G h h0
  vertex_ne {a b} ha hb hab := by
    have e1 := extend_fin y ⟨a, ha⟩
    have e2 := extend_fin y ⟨b, hb⟩
    simp only at e1 e2
    rw [e1, e2]
    exact fun h => hab (congrArg Fin.val (injective_of_fac hF G h))
  normal_ne {t} ht h := by
    obtain ⟨-, a, -, b, hb7, ha, hb⟩ := hF.1 t ht
    have := above_of_fac hF G ha hb hb7
    rw [h, inner_zero_left] at this; exact lt_irrefl _ this

end

/-- The facets of a realization. -/
noncomputable def facets {F : List Face} {y : Fin 7 → ℝ³} {fs : List (Finset (Fin 7))} (hfs : ∀ t, vertices F t ∈ fs) (hR : RealizesFaces y fs) :
    H21.S0xFac F.length (vertices F) y where
  f t := (hR _ (hfs t)).choose
  N t := (InnerProductSpace.toDual ℝ ℝ³).symm (LinearMap.toContinuousLinearMap (hR _ (hfs t)).choose.linear)
  hN t a b := by
    rw [InnerProductSpace.toDual_symm_apply]
    exact ((hR _ (hfs t)).choose.linear_apply_vsub a b).symm
  zero t i := ((hR _ (hfs t)).choose_spec i).1
  neg t i := ((hR _ (hfs t)).choose_spec i).2

/-- **A checked core proves its type, up to its exceptions**: if the solids with these faces that satisfy one of the exceptions have an inward motion, then all of them do.
It is enough to know this for the solid itself or its mirror image, whichever has the orientation of the core. -/
theorem hasInwardMotion_of_core_except {F : List Face} {fs : List (Finset (Fin 7))} {es : List Step} {K : ℕ} {core : List ℕ} {cs : List Condition} (hF : WellFormed F)
    (hfs : ∀ t, vertices F t ∈ fs) (ho : Oriented F es) {n : ℕ} (hc : checkExcept F K (start K n) core cs 0 .none = true)
    {y : Fin 7 → ℝ³} (hcs : ∀ {z : Fin 7 → ℝ³} {N : ℕ → ℝ³}, (z = y ∨ z = fun i => H29.SAT.mir (y i)) → Solid F (extend z) N →
      ∀ c ∈ cs, c.Holds (vec (extend z) N) → HasInwardMotion (univ.image z))
    (hR : RealizesFaces y fs) : HasInwardMotion (univ.image y) := by
  obtain ⟨e, es, rfl⟩ : ∃ e es', es = e :: es' := by cases es with | nil => exact ho.elim | cons e es => exact ⟨e, es, rfl⟩
  -- With the right orientation.
  have right {z : Fin 7 → ℝ³} (hz : z = y ∨ z = fun i => H29.SAT.mir (y i)) (G : H21.S0xFac F.length (vertices F) z)
      (h0 : realTurn (extend z) (extend G.N) e.t e.a e.b e.c = (face F e.t).turn e.a e.b e.c) : HasInwardMotion (univ.image z) := by
    by_contra hno
    have hS := solid_of_fac hF G ho h0
    have hb : Split.NoBetween z := by
      refine Split.noBetween_of_fac G fun i j hij => ?_
      obtain ⟨t, ht, h1, h2⟩ := hF.2 i i.isLt j j.isLt fun h => hij (Fin.ext h).symm
      exact ⟨⟨t, ht⟩, mem_vertices.2 h1, by rw [mem_vertices, Bool.not_eq_true]; exact h2⟩
    exact checkExcept_sound hS (start_sound _ K n) G (extend_fin z) (extend_fin G.N) (injective_of_fac hF G) hb hno (db := .none) (fun c h h' => hno (hcs hz hS c h h')) trivial hc
  have G := facets hfs hR
  by_cases h0 : realTurn (extend y) (extend G.N) e.t e.a e.b e.c = (face F e.t).turn e.a e.b e.c
  · exact right (.inl rfl) G h0
  -- The mirror image has the other orientation.
  refine H29.SAT.hasInwardMotion_of_mir (right (.inr rfl) (H29.SAT.mirFac G) ?_)
  have hmir {n : ℕ} (z : Fin n → ℝ³) (i : ℕ) : extend (fun i => H29.SAT.mir (z i)) i = H29.SAT.mir (extend z i) := by
    unfold extend
    split
    · rfl
    · ext i; fin_cases i <;> simp [H29.SAT.mir]
  have flip : realTurn (extend fun i => H29.SAT.mir (y i)) (extend (H29.SAT.mirFac G).N) e.t e.a e.b e.c = -realTurn (extend y) (extend G.N) e.t e.a e.b e.c := by
    show realTurn (extend fun i => H29.SAT.mir (y i)) (extend fun t => H29.SAT.mir (G.N t)) e.t e.a e.b e.c = _
    simp only [realTurn, hmir, ← H29.SAT.mir_sub, H29.SAT.mir_det3, Left.sign_neg]
  rw [flip]
  have h1 := (step_sound hF G ho.1).1
  have h2 : (face F e.t).turn e.a e.b e.c ≠ 0 := by
    have := ho.1
    simp only [Step.ok, Bool.and_eq_true, bne_iff_ne] at this
    exact this.1.2
  revert h0 h1 h2
  generalize realTurn (extend y) (extend G.N) e.t e.a e.b e.c = r
  generalize (face F e.t).turn e.a e.b e.c = s
  cases r <;> cases s <;> decide

/-- **A checked core proves its type**: every solid with these faces has an inward motion. -/
theorem hasInwardMotion_of_core {F : List Face} {fs : List (Finset (Fin 7))} {es : List Step} {K : ℕ} {core : List ℕ} (hF : WellFormed F)
    (hfs : ∀ t, vertices F t ∈ fs) (ho : Oriented F es) {n : ℕ} (hc : check F K (start K n) core 0 .none = true) {y : Fin 7 → ℝ³} (hR : RealizesFaces y fs) :
    HasInwardMotion (univ.image y) :=
  hasInwardMotion_of_core_except (cs := []) hF hfs ho hc (by simp) hR

/-! ### For the proofs of the exceptions -/

/-- A renaming of the vertices that maps faces to faces gives a solid of the same type. -/
theorem _root_.Minimality.RealizesFaces.comp {x : Fin 7 → ℝ³} {fs : List (Finset (Fin 7))} (hR : RealizesFaces x fs) (σ : Equiv.Perm (Fin 7))
    (h : ∀ f ∈ fs, f.map σ.toEmbedding ∈ fs) : RealizesFaces (x ∘ σ) fs := by
  intro f hf
  obtain ⟨φ, hφ⟩ := hR _ (h f hf)
  refine ⟨φ, fun i => ?_⟩
  have := hφ (σ i)
  rwa [Finset.mem_map_equiv, Equiv.symm_apply_apply] at this

section
variable {F : List Face} {y : Fin 7 → ℝ³} {N : ℕ → ℝ³}

theorem Solid.injective (hS : Solid F (extend y) N) : Function.Injective y := by
  intro i j hij
  by_contra hne
  have := hS.vertex_ne i.isLt j.isLt fun h => hne (Fin.ext h)
  rw [extend_fin, extend_fin] at this; exact this hij

theorem Solid.inner_eq_zero (hS : Solid F (extend y) N) (t : ℕ) (a b : Fin 7) (ha : (face F t).has a = true) (hb : (face F t).has b = true) :
    ⟪N t, y a - y b⟫ = 0 := by
  have := hS.plane ha hb
  rwa [extend_fin, extend_fin] at this

theorem Solid.inner_neg (hS : Solid F (extend y) N) (t : ℕ) (a b : Fin 7) (ha : (face F t).has a = false) (hb : (face F t).has b = true) :
    ⟪N t, y a - y b⟫ < 0 := by
  have := hS.above hb ha a.isLt
  rw [extend_fin, extend_fin, ← neg_sub, inner_neg_right] at this; linarith

theorem vec_extend (a b : Fin 7) : vec (extend y) N (8 * a + b) = y a - y b := by
  have := vec_edge (x := extend y) (N := N) (a := a) (b := b) (by omega) (by omega)
  rwa [extend_fin, extend_fin] at this

theorem isZero_iff {r : ℝ} : (0b101 : ℕ).testBit (bit (SignType.sign r)) = false ↔ r = 0 := by
  rw [← sign_eq_zero_iff]; cases SignType.sign r <;> decide

theorem isNeg_iff {r : ℝ} : (0b110 : ℕ).testBit (bit (SignType.sign r)) = false ↔ r < 0 := by
  rw [← sign_eq_neg_one_iff]; cases SignType.sign r <;> decide

theorem isPos_iff {r : ℝ} : (0b011 : ℕ).testBit (bit (SignType.sign r)) = false ↔ 0 < r := by
  rw [← sign_eq_one_iff]; cases SignType.sign r <;> decide

end

/-- A vector orthogonal to three pairwise orthogonal nonzero vectors is zero. -/
theorem eq_zero_of_orth3 {a b c z : ℝ³} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0)
    (hbc : ⟪b, c⟫ = 0) (h1 : ⟪z, a⟫ = 0) (h2 : ⟪z, b⟫ = 0) (h3 : ⟪z, c⟫ = 0) : z = 0 := by
  by_contra hz
  have key : LinearIndependent ℝ ![a, b, c, z] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero ?_ ?_
    · intro i; fin_cases i <;> simpa using ‹_›
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        first | assumption | rwa [real_inner_comm]
  have := key.fintype_card_le_finrank
  simp at this

end Minimality.SignCore
