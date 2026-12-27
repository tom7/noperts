module
public import Minimality.SignSAT.Tables
/-!
# The sign-matrix SAT bridge (4): checked rows

`rowOK3` decides whether a clause is an instance of one of the schemas proved in `SignSAT.Sem`, with
the signs taken from the tables; `rowOK3_sound` turns a checked clause into a true one for all real
data with `GeoOK` (facets, orientations, and the meaning of the views).
-/

@[expose] public section
set_option autoImplicit false
set_option linter.concreteInstances false -- `[Shape]` and `[TieData]` are parameters without a type
open scoped RealInnerProductSpace
open Classical
namespace Minimality.SignSAT
open Minimality.H29.SAT Minimality.SATTree
/-! ### Fast equality -/

/-- Equality of lists of naturals. -/
def eqNL : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => (a == b) && eqNL as bs
  | _, _ => false

/-- The list equality is equality. -/
private theorem eqNL_iff : ∀ (a b : List Nat), eqNL a b = true ↔ a = b
  | [], [] => by simp [eqNL]
  | [], _ :: _ => by simp [eqNL]
  | _ :: _, [] => by simp [eqNL]
  | a :: as, b :: bs => by simp [eqNL, eqNL_iff as bs]

/-- Fast equality of variables. -/
def eqV : V → V → Bool
  | .tru, .tru => true
  | .br a b c d, .br a' b' c' d' => (a == a') && (b == b') && (c == c') && (d == d')
  | .lv a b c p q, .lv a' b' c' p' q' => (a == a') && (b == b') && (c == c') && (p == p') && (q == q')
  | .mv e f g, .mv e' f' g' => (e == e') && (f == f') && (g == g')
  | .fv t p q, .fv t' p' q' => (t == t') && (p == p') && (q == q')
  | .nv r s t, .nv r' s' t' => (r == r') && (s == s') && (t == t')
  | .kv t e f, .kv t' e' f' => (t == t') && (e == e') && (f == f')
  | .ng a, .ng a' => eqV a a'
  | .gate sa a sb b, .gate sa' a' sb' b' => (sa == sa') && eqV a a' && (sb == sb') && eqV b b'
  | .tp e f, .tp e' f' => (e == e') && (f == f')
  | .tq e f, .tq e' f' => (e == e') && (f == f')
  | .tpv e m s, .tpv e' m' s' => (e == e') && (m == m') && (s == s')
  | .yv e p1 p2 q1 q2, .yv e' p1' p2' q1' q2' =>
    (e == e') && (p1 == p1') && (p2 == p2') && (q1 == q1') && (q2 == q2')
  | .fail e c, .fail e' c' => (e == e') && eqNL c c'
  | .ltl e d ep p q, .ltl e' d' ep' p' q' => (e == e') && (d == d') && (ep == ep') && (p == p') && (q == q')
  | .yl e d ep c p1 p2 q1 q2, .yl e' d' ep' c' p1' p2' q1' q2' =>
    (e == e') && (d == d') && (ep == ep') && eqNL c c' && (p1 == p1') && (p2 == p2') && (q1 == q1') && (q2 == q2')
  | .faill e d ep c, .faill e' d' ep' c' => (e == e') && (d == d') && (ep == ep') && eqNL c c'
  | _, _ => false

/-- `eqV` is equality of variables. -/
private theorem eqV_iff : ∀ (a b : V), eqV a b = true ↔ a = b := by
  intro a
  induction a with
  | tru => intro b; cases b <;> simp [eqV]
  | br a b c d => intro w; cases w <;> simp [eqV, and_assoc]
  | lv a b c p q => intro w; cases w <;> simp [eqV, and_assoc]
  | mv e f g => intro w; cases w <;> simp [eqV, and_assoc]
  | fv t p q => intro w; cases w <;> simp [eqV, and_assoc]
  | nv r s t => intro w; cases w <;> simp [eqV, and_assoc]
  | kv t e f => intro w; cases w <;> simp [eqV, and_assoc]
  | ng a iha => intro w; cases w <;> simp [eqV, iha]
  | gate sa a sb b iha ihb => intro w; cases w <;> simp [eqV, iha, ihb, and_assoc]
  | tp e f => intro w; cases w <;> simp [eqV]
  | tq e f => intro w; cases w <;> simp [eqV]
  | tpv e m s => intro w; cases w <;> simp [eqV, and_assoc]
  | yv e p1 p2 q1 q2 => intro w; cases w <;> simp [eqV, and_assoc]
  | fail e c => intro w; cases w <;> simp [eqV, eqNL_iff]
  | ltl e d ep p q => intro w; cases w <;> simp [eqV, and_assoc]
  | yl e d ep c p1 p2 q1 q2 => intro w; cases w <;> simp [eqV, eqNL_iff, and_assoc]
  | faill e d ep c => intro w; cases w <;> simp [eqV, eqNL_iff, and_assoc]

/-- Fast equality of literals. -/
def eqL (a b : Lit) : Bool := (a.1 == b.1) && eqV a.2 b.2

/-- `eqL` is equality. -/
theorem eqL_iff (a b : Lit) : eqL a b = true ↔ a = b := by
  obtain ⟨s, v⟩ := a; obtain ⟨s', v'⟩ := b
  simp [eqL, eqV_iff]

/-- `covers` with fast equality. -/
def coversF (cl s : List Lit) : Bool := s.all fun l => eqL l lfalse || cl.any (eqL l)

/-- `coversF` is `covers`. -/
theorem coversF_eq (cl s : List Lit) : coversF cl s = covers cl s := by
  rw [Bool.eq_iff_iff]
  simp [coversF, covers, List.all_eq_true, List.any_eq_true, eqL_iff]

/-- Some clause of the list is covered. -/
def anyCov (cl : List Lit) (S : List (List Lit)) : Bool := S.any (coversF cl)

/-- If every clause of `S` holds, a clause covering one of them holds. -/
theorem anyCov_holds {ρ : V → Bool} (hP : Proper ρ) {cl : List Lit} {S : List (List Lit)}
    (h : anyCov cl S = true) (hS : ∀ s ∈ S, Holds ρ s) : Holds ρ cl := by
  obtain ⟨s, hs, hc⟩ := List.any_eq_true.mp h
  rw [coversF_eq] at hc
  exact Holds.of_covers hP hc (hS s hs)

/-! ### What the rows need from the real data -/

/-- Parameter `i` of a row (0 if absent). -/
def prm (p : List Nat) (i : Nat) : Nat := p.getD i 0

variable [Shape]

/-- The facts about the real data that the rows use. -/
structure GeoOK (g : Geo) : Prop where
  hF : FacOK g
  hO : OriOK g
  hv : ∀ e, e < 21 → g.vv e ≠ 0

/-- The view of the pair `a < b < 7` is the difference `x a - x b`. -/
theorem vv_EI (g : Geo) {a b : Nat} (hab : a < b) (hb : b < 7) : g.vv (EI a b) = g.x a - g.x b := by
  have key : ∀ a < 7, ∀ b < 7, a < b → EI a b < 21 ∧ EA (EI a b) = a ∧ EB (EI a b) = b := by
    decide +kernel
  obtain ⟨h1, h2, h3⟩ := key a (by omega) b hb hab
  simp only [Geo.vv, h1, ite_true, Geo.dv, h2, h3]

/-- Views below 21 are the differences. -/
theorem vv_lt (g : Geo) {e : Nat} (h : e < 21) : g.vv e = g.dv e := by simp [Geo.vv, h]

/-- Table of the tables: `tab3` keys. -/
abbrev EOK (g : Geo) : Prop :=
  EntOK tab3 g (fun a b c => hasTri a b c = true) (fun a b c => hasNl a b c = true)
    (fun _t p q => p < 7 ∧ q < 7)

/-- The tables tell the truth for a shape with `GeoOK`. -/
theorem GeoOK.eok [ShapeOK] [OriTabOK] [TabOK] {g : Geo} (h : GeoOK g) : EOK g := entOK_tab3 h.hF h.hO

/-! ### The schemas, with their side conditions -/

/-- Cramer row: sorted facets, points, keys. -/
def cramerOK (p : List Nat) (cl : List Lit) : Bool :=
  let a := prm p 0; let b := prm p 1; let c := prm p 2; let d := prm p 3; let q1 := prm p 4; let q2 := prm p 5
  decide (a < b ∧ b < c ∧ c < d ∧ d < Shape.nF ∧ q1 < 7 ∧ q2 < 7) &&
  hasNl b c d && hasNl a c d && hasNl a b d && hasNl a b c &&
  anyCov cl (cramer tab3 a b c d q1 q2)

/-- The `row3` row. -/
def row3OK (p : List Nat) (cl : List Lit) : Bool :=
  decide (prm p 0 < nV ∧ prm p 1 < 7 ∧ prm p 2 < 7 ∧ prm p 3 < 7 ∧ prm p 1 ≠ prm p 2 ∧
    prm p 2 ≠ prm p 3 ∧ prm p 3 ≠ prm p 1) &&
  anyCov cl (row3 (prm p 0) (prm p 1) (prm p 2) (prm p 3))

/-- The `row4` row: five numbers, four triples of the table. -/
def row4OK (p : List Nat) (cl : List Lit) : Bool :=
  let e := prm p 0; let f0 := prm p 1; let f1 := prm p 2; let f2 := prm p 3; let f3 := prm p 4
  decide (e < nV ∧ f0 < 21 ∧ f1 < 21 ∧ f2 < 21 ∧ f3 < 21) &&
  hasTri f1 f2 f3 && hasTri f0 f2 f3 && hasTri f0 f1 f3 &&
  hasTri f0 f1 f2 && anyCov cl (row4 tab3 e f0 f1 f2 f3)

/-- Line view `L` by its two facets. -/
def lineOf (L : Nat) : Nat × Nat := Shape.lines.getD (L - 21) (0, 0)

/-- The kappa sign claimed by a line row is the sign of the constant `Aconst` of its facet. -/
def kapChk (p : List Nat) : Bool :=
  let ab := lineOf (prm p 1)
  let a := if prm p 2 = 0 then ab.1 else ab.2
  let c := Aconst a (prm p 3) (prm p 4)
  let σ : Int := if prm p 2 = 0 then 1 else -1
  decide (σ * c ≠ 0) && (decide (0 < σ * c) == (prm p 5 == 1))

/-- Side conditions of a line row (`r` the view, `L` the line view, the edges `e1, e2` of the facet). -/
def lineSide (r L side e1 e2 : Nat) : Bool :=
  let ab := lineOf L
  let a := if side = 0 then ab.1 else ab.2
  decide (r < nV ∧ 21 ≤ L ∧ L < nV ∧ side < 2 ∧ e1 < 21 ∧ e2 < 21 ∧ a < Shape.nF) &&
  inF a (EA e1) && inF a (EB e1) && inF a (EA e2) && inF a (EB e2)

/-- The line row (parameters `r L side e1 e2 kap`). -/
def lineOK (p : List Nat) (cl : List Lit) : Bool :=
  lineSide (prm p 0) (prm p 1) (prm p 2) (prm p 3) (prm p 4) && kapChk p &&
  anyCov cl (lineS tab3 (prm p 0) (prm p 1)
    (if prm p 2 = 0 then (lineOf (prm p 1)).2 else (lineOf (prm p 1)).1)
    (prm p 3) (prm p 4) (prm p 5 == 1))

/-- A shape entry (an atom with a positive and a negative variable). -/
def isAtom : V → Bool
  | .br .. | .lv .. | .mv .. | .fv .. | .nv .. | .kv .. => true
  | _ => false

/-- Sign exclusion row: `not v, not (ng v)` for an atom `v`. -/
def signOK (cl : List Lit) : Bool :=
  cl.any fun l => isAtom l.2 && coversF cl [(false, l.2), (false, V.ng l.2)]

/-- `T` exclusion row. -/
def texclOK (cl : List Lit) : Bool :=
  cl.any fun l => match l.2 with
    | .tp e f => coversF cl [(false, V.tp e f), (false, V.tq e f)]
    | _ => false

/-- The clauses of a `y` row: `y` implies each of its four weak inequalities. -/
def yS (e p1 p2 q1 q2 : Nat) : List (List Lit) :=
  [p1, p2].flatMap fun p => [q1, q2].map fun q =>
    [(false, V.yv e p1 p2 q1 q2), (ordS e p q).2.neg]

/-- A `y` row. -/
def yOK (cl : List Lit) : Bool :=
  cl.any fun l => match l with
    | (false, .yv e p1 p2 q1 q2) =>
      decide (e < nV ∧ p1 < 7 ∧ p2 < 7 ∧ q1 < 7 ∧ q2 < 7 ∧ p1 ≠ q1 ∧ p1 ≠ q2 ∧ p2 ≠ q1 ∧ p2 ≠ q2) &&
      anyCov cl (yS e p1 p2 q1 q2)
    | _ => false

/-- The clause of a failure row. -/
def failS (e : Nat) (c : List Nat) : List Lit :=
  (false, V.fail e c) :: (alts c).map fun t => (true, V.yv e t.1 t.2.1 t.2.2.1 t.2.2.2)

/-- A failure row. -/
def failOK (cl : List Lit) : Bool :=
  cl.any fun l => match l with
    | (false, .fail e c) => coversF cl (failS e c)
    | _ => false

/-- A gate row: some literal names a gate whose operands give the gate by `andL`, and the clause covers one of the
three clauses of `y = a and b`. -/
def gateOK (cl : List Lit) : Bool :=
  cl.any fun l => match l.2 with
    | .gate sa a sb b =>
      eqL (andL (sa, a) (sb, b)) (true, V.gate sa a sb b) &&
      anyCov cl [[Lit.neg (true, V.gate sa a sb b), (sa, a)], [Lit.neg (true, V.gate sa a sb b), (sb, b)],
        [(true, V.gate sa a sb b), Lit.neg (sa, a), Lit.neg (sb, b)]]
    | _ => false

/-- The check of the families that are not rules or witnesses. -/
def rowOK3 (fam : Nat) (p : List Nat) (cl : List Lit) : Bool :=
  match fam with
  | 8 => cramerOK p cl
  | 11 => texclOK cl
  | 12 => row3OK p cl
  | 13 => row4OK p cl
  | 14 => lineOK p cl
  | 15 => yOK cl
  | 16 => failOK cl
  | 20 => gateOK cl
  | 21 => signOK cl
  | _ => false
omit [Shape] in
/-- Swapping the factors of the cross product negates it. -/
private theorem cross_swap' (a b : ℝ³) : cross b a = -cross a b := by
  ext i; fin_cases i <;> simp [cross_apply_zero, cross_apply_one, cross_apply_two] <;> ring

omit [Shape] in
/-- Sign bookkeeping: `c d > 0` and the sign of `s c` give the sign of `s d`. -/
private theorem kap_core (s c : Int) (d : ℝ) (hc : c ≠ 0) (S : 0 < (c : ℝ) * d)
    (hsc : s * c ≠ 0) : (0 < s * c → 0 < (s : ℝ) * d) ∧ (¬ 0 < s * c → (s : ℝ) * d < 0) := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have e : ∀ _ : Unit, ((s : ℝ) * c) * ((c : ℝ) * d) = (c : ℝ) ^ 2 * ((s : ℝ) * d) := fun _ => by ring
  constructor
  · intro hp
    have hp' : (0 : ℝ) < (s : ℝ) * c := by exact_mod_cast hp
    have : 0 < ((s : ℝ) * c) * ((c : ℝ) * d) := mul_pos hp' S
    rw [e ()] at this
    exact (pos_iff_pos_of_mul_pos this).mp (by positivity)
  · intro hp
    have hp' : (s : ℝ) * c < 0 := by
      have : s * c < 0 := lt_of_le_of_ne (not_lt.mp hp) hsc
      exact_mod_cast this
    have : ((s : ℝ) * c) * ((c : ℝ) * d) < 0 := mul_neg_of_neg_of_pos hp' S
    rw [e ()] at this
    exact not_le.mp fun h => absurd this (not_lt.mpr (mul_nonneg (sq_nonneg _) h))

/-- The kappa sign of a line row is the sign of `s * det(d1, d2, N a)`, from the constant `Aconst`. -/
private theorem kap_sign [OriTabOK] {g : Geo} (hO : OriOK g) (a x y : Nat) (s : Int)
    (hne : s * Aconst a x y ≠ 0) (kp : Bool) (hk : decide (0 < s * Aconst a x y) = kp) :
    (if kp then 0 < (s : ℝ) * det3 (g.dv x) (g.dv y) (g.N a)
      else (s : ℝ) * det3 (g.dv x) (g.dv y) (g.N a) < 0) := by
  have hc : Aconst a x y ≠ 0 := fun h0 => hne (by rw [h0]; simp)
  have K := kap_core s _ _ hc (Aconst_sound hO _ _ _ hc) hne
  cases kp
  · simp only [decide_eq_false_iff_not] at hk
    simpa using K.2 hk
  · simp only [decide_eq_true_eq] at hk
    simpa using K.1 hk

/-- The `cramer` rows are true. -/
private theorem cramerOK_sound [ShapeOK] [OriTabOK] [TabOK] {g : Geo} (hG : GeoOK g) {p : List Nat} {cl : List Lit}
    (h : cramerOK p cl = true) : Holds (rho g) cl := by
  unfold cramerOK at h
  simp only [] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, -, -, -, h1, h2⟩, k1⟩, k2⟩, k3⟩, k4⟩, hc⟩ := h
  exact anyCov_holds (rho_proper g) hc
    (cramer_sound hG.eok _ _ _ _ _ _ k1 k2 k3 k4 ⟨h1, h2⟩ ⟨h1, h2⟩ ⟨h1, h2⟩ ⟨h1, h2⟩)

/-- The `row3` rows are true. -/
private theorem row3OK_sound {g : Geo} (hG : GeoOK g) {p : List Nat} {cl : List Lit}
    (h : row3OK p cl = true) : Holds (rho g) cl := by
  unfold row3OK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨he, ha, hb, hc, h1, h2, h3⟩, hcov⟩ := h
  exact anyCov_holds (rho_proper g) hcov
    (row3_sound _ _ _ _ (fun h' => hG.hv _ h') (fun a b hab hb => vv_EI g hab hb) ha hb hc h1 h2 h3)

/-- The `row4` rows are true. -/
private theorem row4OK_sound [ShapeOK] [OriTabOK] [TabOK] {g : Geo} (hG : GeoOK g) {p : List Nat} {cl : List Lit}
    (h : row4OK p cl = true) : Holds (rho g) cl := by
  unfold row4OK at h
  simp only [] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, h0, h1, h2, h3⟩, k1⟩, k2⟩, k3⟩, k4⟩, hcov⟩ := h
  exact anyCov_holds (rho_proper g) hcov
    (row4_sound hG.eok _ _ _ _ _ (fun h' => hG.hv _ h') (fun f hf => vv_lt g hf) h0 h1 h2 h3 k1 k2 k3 k4)

/-- The Shape.lines of the encoder are pairs of distinct facets below 8. -/
class LinesOK : Prop where
  ok : ∀ p ∈ Shape.lines, p.1 < Shape.nF ∧ p.2 < Shape.nF
theorem lines_ok [LinesOK] : ∀ p ∈ Shape.lines, p.1 < Shape.nF ∧ p.2 < Shape.nF := LinesOK.ok

/-- The `line` rows are true. -/
private theorem lineOK_sound [ShapeOK] [OriTabOK] [TabOK] [LinesOK]
    {g : Geo} (hG : GeoOK g) {p : List Nat} {cl : List Lit}
    (h : lineOK p cl = true) : Holds (rho g) cl := by
  unfold lineOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hside, hkap⟩, hcov⟩ := h
  refine anyCov_holds (rho_proper g) hcov ?_
  unfold lineSide at hside
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hside
  obtain ⟨⟨⟨⟨⟨hr, hL21, hL36, hsd, he1, he2, ha⟩, i1⟩, i2⟩, i3⟩, i4⟩ := hside
  unfold kapChk at hkap
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hkap
  obtain ⟨hne, hk⟩ := hkap
  set r := prm p 0; set L := prm p 1; set side := prm p 2; set e1 := prm p 3; set e2 := prm p 4
  have hlm : lineOf L ∈ Shape.lines := by
    unfold lineOf
    have : L - 21 < Shape.lines.length := by unfold nV at *; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    exact List.getElem_mem this
  have hvL : g.vv L = cross (g.N (lineOf L).1) (g.N (lineOf L).2) := by
    simp only [Geo.vv, show ¬ L < 21 by omega, ite_false]; rfl
  have hA : ∀ a, a < Shape.nF → g.N a ≠ 0 := fun a ha h0 => by
    have := hG.hF.nn a ha; rw [h0] at this; simp at this
  have hEA1 := EAB_lt e1 he1
  have hEA2 := EAB_lt e2 he2
  have hbound := lines_ok _ hlm
  by_cases hs0 : side = 0
  · simp only [hs0, ite_true] at ha i1 i2 i3 i4 hne hk ⊢
    have hkk := kap_sign (g := g) hG.hO (lineOf L).1 e1 e2 1 (by simpa using hne) (prm p 5 == 1) (by
      simpa using hk)
    refine line_sound hG.eok (σ := ((1 : Int) : ℝ)) (a := (lineOf L).1) (b := (lineOf L).2) (by norm_num)
      (fun h' => hG.hv _ h') hL21 he1 he2 (by rw [hvL]; simp) (vv_lt g he1) (vv_lt g he2)
      (hG.hF.zero _ _ _ i1 i2) (hG.hF.zero _ _ _ i3 i4) (hA _ ha) ⟨hEA1.1, hEA1.2⟩ ⟨hEA2.1, hEA2.2⟩ ?_
    simpa using hkk
  · simp only [hs0, ite_false] at ha i1 i2 i3 i4 hne hk ⊢
    have hkk := kap_sign (g := g) hG.hO (lineOf L).2 e1 e2 (-1) (by simpa using hne) (prm p 5 == 1) (by
      simpa using hk)
    refine line_sound hG.eok (σ := ((-1 : Int) : ℝ)) (a := (lineOf L).2) (b := (lineOf L).1) (by norm_num)
      (fun h' => hG.hv _ h') hL21 he1 he2 (by rw [hvL, cross_swap']; simp) (vv_lt g he1) (vv_lt g he2)
      (hG.hF.zero _ _ _ i1 i2) (hG.hF.zero _ _ _ i3 i4) (hA _ ha) ⟨hEA1.1, hEA1.2⟩ ⟨hEA2.1, hEA2.2⟩ ?_
    simpa using hkk

/-- Every atom is true exactly when its entry is positive. -/
theorem rho_atom (g : Geo) {v : V} (h : isAtom v = true) : rho g v = decide (0 < g.atom v) := by
  cases v <;> simp_all [isAtom, rho]

/-- Sign exclusion rows are true. -/
private theorem signOK_sound (g : Geo) {cl : List Lit} (h : signOK cl = true) : Holds (rho g) cl := by
  obtain ⟨l, -, hl⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at hl
  rw [coversF_eq] at hl
  exact Holds.of_covers (rho_proper g) hl.2 (sign_excl g l.2 (rho_atom g hl.1))

/-- `T` exclusion rows are true. -/
private theorem texclOK_sound (g : Geo) {cl : List Lit} (h : texclOK cl = true) : Holds (rho g) cl := by
  obtain ⟨l, -, hl⟩ := List.any_eq_true.mp h
  obtain ⟨s, v⟩ := l
  cases v <;> simp only [Bool.false_eq_true] at hl
  rename_i e f
  rw [coversF_eq] at hl
  exact Holds.of_covers (rho_proper g) hl (texcl g e f)

/-- `y` rows are true. -/
private theorem yOK_sound (g : Geo) (hG : GeoOK g) {cl : List Lit} (h : yOK cl = true) : Holds (rho g) cl := by
  obtain ⟨l, -, hl⟩ := List.any_eq_true.mp h
  obtain ⟨s, v⟩ := l
  cases s <;> cases v <;> simp only [Bool.false_eq_true] at hl
  rename_i e p1 p2 q1 q2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨he, h1, h2, h3, h4, n1, n2, n3, n4⟩, hcov⟩ := hl
  refine anyCov_holds (rho_proper g) hcov ?_
  intro s hs
  simp only [yS, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hs
  obtain ⟨a, ha, b, hb, rfl⟩ := hs
  exact y_rows g e p1 p2 q1 q2 (fun h' => hG.hv _ h') (fun a b hab hb => vv_EI g hab hb) h1 h2 h3 h4 n1 n2 n3 n4 a b
    (by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto)

/-- `fail` rows are true. -/
private theorem failOK_sound (g : Geo) {cl : List Lit} (h : failOK cl = true) : Holds (rho g) cl := by
  obtain ⟨l, -, hl⟩ := List.any_eq_true.mp h
  obtain ⟨s, v⟩ := l
  cases s <;> cases v <;> simp only [Bool.false_eq_true] at hl
  rename_i e c
  rw [coversF_eq] at hl
  exact Holds.of_covers (rho_proper g) hl (failbig g e c)

/-- Gate rows are true. -/
private theorem gateOK_sound (g : Geo) {cl : List Lit} (h : gateOK cl = true) : Holds (rho g) cl := by
  obtain ⟨l, -, hl⟩ := List.any_eq_true.mp h
  obtain ⟨s, v⟩ := l
  cases v <;> simp only [Bool.false_eq_true] at hl
  rename_i sa a sb b
  simp only [Bool.and_eq_true] at hl
  obtain ⟨he, hcov⟩ := hl
  rw [eqL_iff] at he
  have G := gate_rows g (sa, a) (sb, b)
  rw [he] at G
  refine anyCov_holds (rho_proper g) hcov ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact G.1
  · exact G.2.1
  · exact G.2.2

/-- **Every row of these families that passes the check is true of the real data.** -/
theorem rowOK3_sound [ShapeOK] [OriTabOK] [TabOK] [LinesOK]
    {g : Geo} (hG : GeoOK g) {fam : Nat} {p : List Nat} {cl : List Lit}
    (h : rowOK3 fam p cl = true) : Holds (rho g) cl := by
  unfold rowOK3 at h
  match fam, h with
  | 8, h => exact cramerOK_sound hG h
  | 11, h => exact texclOK_sound g h
  | 12, h => exact row3OK_sound hG h
  | 13, h => exact row4OK_sound hG h
  | 14, h => exact lineOK_sound hG h
  | 15, h => exact yOK_sound g hG h
  | 16, h => exact failOK_sound g h
  | 20, h => exact gateOK_sound g h
  | 21, h => exact signOK_sound g h
  | n + 22, h => simp at h
  | 0, h => simp at h
  | 1, h => simp at h
  | 2, h => simp at h
  | 3, h => simp at h
  | 4, h => simp at h
  | 5, h => simp at h
  | 6, h => simp at h
  | 7, h => simp at h
  | 9, h => simp at h
  | 10, h => simp at h
  | 17, h => simp at h
  | 18, h => simp at h
  | 19, h => simp at h

end Minimality.SignSAT
