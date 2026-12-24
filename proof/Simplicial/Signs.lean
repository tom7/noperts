module

public import Minimality.ClassifySigns
public import Simplicial.Types

@[expose] public section

/-!
# Classification of the simplicial types: the certificate checker

The combinatorial half of `exists_simplicialType` (`Simplicial/Classify.lean`), by the method of
`Minimality/ClassifySigns.lean`: seven labelled points are described by the 35 signs `σ i` of
their orientation determinants. `Hyps σ` collects what the geometry supplies when `{0,1,2}` is a
facet and no facet plane contains four points. `Good σ` says that the ten faces of one of the
five types, relabelled, are cut out with one common sign. `check` verifies a decision tree and
`check_sound` shows that a passing tree proves `Hyps σ → Good σ`. The partial sign vectors and
the leaf tests for Grassmann–Plücker and convex position are those of `Minimality.Classify`.
-/

namespace Simplicial

open Minimality.Classify

/-- Extending by the value of `σ` at `v`. -/
theorem ext_update {P : PSig} {σ : Fin 35 → SignType} (h : Ext P σ) (v : Fin 35) :
    Ext (Function.update P v (some (σ v))) σ := by
  intro i s hi
  by_cases hiv : i = v
  · subst hiv
    simp only [Function.update_self, Option.some.injEq] at hi
    exact hi
  · rw [Function.update_of_ne hiv] at hi
    exact h i s hi


/-- A decided sign of a partial vector is the sign of every extension. -/
theorem fsg_of_dfd {P : PSig} {σ : Fin 35 → SignType} (h : Ext P σ) {a b c d : Fin 7}
    (hd : dfd P a b c d = true) : fsg σ a b c d = pv P a b c d := by
  unfold dfd at hd
  unfold pv fsg
  unfold psg at hd ⊢
  split_ifs at hd ⊢ with h0
  · rw [h0]; rfl
  · cases hPi : P (lookup a b c d).1 with
    | none => simp [hPi] at hd
    | some t => simp [h _ _ hPi]


theorem slt_iff (a b : SignType) : slt a b = true ↔ a < b := by
  cases a <;> cases b <;> decide


/-! ### Soundness -/

theorem injB_spec {h : Fin 7 → Fin 7} (hb : injB h = true) : Function.Injective h := by
  intro i j hij
  simp only [injB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hb
  rcases hb i j with h1 | h1
  · exact absurd hij h1
  · exact h1


/-- A decided lexicographic comparison holds for every extension. -/
theorem symLess_sound {P : PSig} {σ : Fin 35 → SignType} (hE : Ext P σ) (h : Fin 7 → Fin 7) :
    ∀ l, symLess P h l = true → List.Lex (· < ·) (l.map (act σ h)) (l.map σ)
  | [], hl => by simp [symLess] at hl
  | v :: vs, hl => by
    simp only [symLess, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hl
    obtain ⟨⟨hs, hd⟩, hl⟩ := hl
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hs
    have hσ : σ v = t := hE v t ht
    have hact : act σ h v = pact P h v := by
      simp only [pdfd, Bool.and_eq_true] at hd
      rw [act, pact, fsg_of_dfd hE hd.1, fsg_of_dfd hE hd.2]
    rw [ht, Option.getD_some] at hl
    simp only [List.map_cons]
    rcases hl with hlt | ⟨heq, hrest⟩
    · rw [hact, hσ]
      exact List.Lex.rel ((slt_iff _ _).mp hlt)
    · rw [hact, hσ, heq]
      exact List.Lex.cons (symLess_sound hE h vs hrest)


/-- The order in which sign vectors are compared lexicographically (the 4-sets with more points
of `{0,1,2}` first). -/
def lexOrd : List (Fin 35) :=
  [0, 1, 5, 15, 2, 3, 4, 6, 7, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 25, 26, 27, 12, 13, 14, 22,
    23, 24, 28, 29, 30, 31, 32, 33, 34]

/-- The sign conditions supplied by the geometry. -/
structure Hyps (σ : Fin 35 → SignType) : Prop where
  gp : ∀ x y a b c d, gpV σ x y a b c d = false
  tet : ∀ v a b c d : Fin 7, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
    tetV (fsg σ a b c d) (fsg σ v b c d) (fsg σ a v c d) (fsg σ a b v d) (fsg σ a b c v) = false
  /-- `{0,1,2}` is a facet, with sign `+`. -/
  fac : ∀ l : Fin 7, 3 ≤ l.val → fsg σ 0 1 2 l = .pos
  /-- A plane through three of the points that has no points on one side has no fourth point. -/
  simp : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c → ∀ s : SignType,
    (∀ l, fsg σ a b c l = .zero ∨ fsg σ a b c l = s) →
    ∀ l, l ≠ a → l ≠ b → l ≠ c → fsg σ a b c l ≠ .zero
  canon : ∀ h : Fin 7 → Fin 7, Function.Injective h → (∀ i, (h i).val < 3 ↔ i.val < 3) →
    ¬ List.Lex (· < ·) (lexOrd.map (act σ h)) (lexOrd.map σ)

/-- The conclusion: for some type and relabelling `π`, at every face the other four points have
the same nonzero sign `s`, common to all faces. -/
def Good (σ : Fin 35 → SignType) : Prop :=
  ∃ (k : Fin 5) (π : Fin 7 → Fin 7) (s : SignType), Function.Injective π ∧ s ≠ .zero ∧
    ∀ f ∈ faces k, ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 →
      fsg σ (π f.1) (π f.2.1) (π f.2.2) (π l) = s

/-- Leaf: the point `l` is not on the positive side of `(0,1,2)`. -/
def facLeaf (P : PSig) (l : Fin 7) : Bool :=
  decide (3 ≤ l.val) && dfd P 0 1 2 l && pv P 0 1 2 l != .pos

/-- Leaf: a plane `abc` with no point on one side, and a fourth point on it. -/
def simpLeaf (P : PSig) (a b c : Fin 7) : Bool :=
  a != b && a != c && b != c && ((List.finRange 7).all fun l => dfd P a b c l) &&
    ([SignType.pos, SignType.neg].any fun s =>
      (List.finRange 7).all fun l => pv P a b c l == .zero || pv P a b c l == s) &&
    (List.finRange 7).any fun l => l != a && l != b && l != c && pv P a b c l == .zero

/-- `h` maps `{0,1,2}` onto itself (checked). -/
def qpresB (h : Fin 7 → Fin 7) : Bool :=
  (List.finRange 7).all fun i => decide ((h i).val < 3) == decide (i.val < 3)

/-- Leaf: `h` is a relabelling preserving `{0,1,2}` whose image is lexicographically smaller. -/
def symLeaf (P : PSig) (h : Fin 7 → Fin 7) : Bool := injB h && qpresB h && symLess P h lexOrd

/-- Leaf: the faces of type `30 + k`, relabelled by `π`, are cut out with sign `s`. -/
def accLeaf (P : PSig) (k : Fin 5) (π : Fin 7 → Fin 7) (s : SignType) : Bool :=
  injB π && s != .zero && (faces k).all fun f => (List.finRange 7).all fun l =>
    l == f.1 || l == f.2.1 || l == f.2.2 ||
      (dfd P (π f.1) (π f.2.1) (π f.2.2) (π l) && pv P (π f.1) (π f.2.1) (π f.2.2) (π l) == s)

/-- A decision tree over the signs. -/
inductive Cert where
  /-- branch on the sign `v` (children `-`, `0`, `+`) -/
  | br (v : Fin 35) (n z p : Cert)
  /-- a violated Grassmann–Plücker relation -/
  | gp (x y a b c d : Fin 7)
  /-- a point in a tetrahedron -/
  | tet (v a b c d : Fin 7)
  /-- `l` not on the positive side of `(0,1,2)` -/
  | fac (l : Fin 7)
  /-- a facet plane `abc` with a fourth point -/
  | simp (a b c : Fin 7)
  /-- the relabelling by `h` is lexicographically smaller -/
  | sym (h : Fin 7 → Fin 7)
  /-- type `30 + k`, relabelled by `π`, with sign `s` -/
  | acc (k : Fin 5) (π : Fin 7 → Fin 7) (s : SignType)

/-- The certificate checker. -/
def check : Cert → PSig → Bool
  | .br v n z p, P => check n (Function.update P v (some .neg)) &&
      check z (Function.update P v (some .zero)) && check p (Function.update P v (some .pos))
  | .gp x y a b c d, P => gpLeaf P x y a b c d
  | .tet v a b c d, P => tetLeaf P v a b c d
  | .fac l, P => facLeaf P l
  | .simp a b c, P => simpLeaf P a b c
  | .sym h, P => symLeaf P h
  | .acc k π s, P => accLeaf P k π s

theorem qpresB_spec {h : Fin 7 → Fin 7} (hb : qpresB h = true) (i : Fin 7) :
    (h i).val < 3 ↔ i.val < 3 := by
  simp only [qpresB, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq,
    decide_eq_decide] at hb
  exact hb i

/-- **Soundness of the checker.** -/
theorem check_sound : ∀ (c : Cert) (P : PSig), check c P = true →
    ∀ σ, Ext P σ → Hyps σ → Good σ
  | .br v n z p, P, hc, σ, hE, hH => by
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨⟨hn, hz⟩, hp⟩ := hc
    have hE' := ext_update hE v
    cases hv : σ v with
    | neg => rw [hv] at hE'; exact check_sound n _ hn σ hE' hH
    | zero => rw [hv] at hE'; exact check_sound z _ hz σ hE' hH
    | pos => rw [hv] at hE'; exact check_sound p _ hp σ hE' hH
  | .gp x y a b c d, P, hc, σ, hE, hH => by
    simp only [check, gpLeaf, Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hv⟩ := hc
    have := hH.gp x y a b c d
    rw [gpV, fsg_of_dfd hE h1, fsg_of_dfd hE h2, fsg_of_dfd hE h3, fsg_of_dfd hE h4,
      fsg_of_dfd hE h5, fsg_of_dfd hE h6, hv] at this
    exact absurd this (by decide)
  | .tet v a b c d, P, hc, σ, hE, hH => by
    simp only [check, tetLeaf, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc'⟩, hd⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hv⟩ := hc
    have := hH.tet v a b c d ha hb hc' hd
    rw [fsg_of_dfd hE h1, fsg_of_dfd hE h2, fsg_of_dfd hE h3, fsg_of_dfd hE h4,
      fsg_of_dfd hE h5, hv] at this
    exact absurd this (by decide)
  | .fac l, P, hc, σ, hE, hH => by
    simp only [check, facLeaf, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
    have := hH.fac l hc.1.1
    rw [fsg_of_dfd hE hc.1.2] at this
    exact absurd this hc.2
  | .simp a b c, P, hc, σ, hE, hH => by
    simp only [check, simpLeaf, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
      List.any_eq_true, List.mem_finRange, true_implies, true_and, Bool.or_eq_true,
      beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨hab, hac⟩, hbc⟩, hd⟩, s, -, hs⟩, l, ⟨⟨hla, hlb⟩, hlc⟩, hl⟩ := hc
    exact absurd ((fsg_of_dfd hE (hd l)).trans hl) (hH.simp a b c hab hac hbc s
      (fun m => by rw [fsg_of_dfd hE (hd m)]; exact hs m) l hla hlb hlc)
  | .sym h, P, hc, σ, hE, hH => by
    simp only [check, symLeaf, Bool.and_eq_true] at hc
    obtain ⟨⟨hi, hq⟩, hs⟩ := hc
    exact absurd (symLess_sound hE h lexOrd hs) (hH.canon h (injB_spec hi) (qpresB_spec hq))
  | .acc k π s, P, hc, σ, hE, _ => by
    simp only [check, accLeaf, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      true_implies, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
    refine ⟨k, π, s, injB_spec hc.1.1, hc.1.2, fun f hf l h1 h2 h3 => ?_⟩
    rcases hc.2 f hf l with ((h | h) | h) | h
    · exact absurd h h1
    · exact absurd h h2
    · exact absurd h h3
    · rw [fsg_of_dfd hE h.1, h.2]

end Simplicial

end
