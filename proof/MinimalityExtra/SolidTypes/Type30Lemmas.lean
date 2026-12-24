module

public import MinimalityExtra.LevelCertLemmas

/-!
# Tetrahedra with three caps: the list of lemmas
-/

@[expose] public section

set_option maxRecDepth 100000
open Finset MinimalityExtra Minimality.SAT.Checker
namespace Minimality.SignCert.T30Outside

/-- The type, with its edges. -/
def type : CombType where
  faces := 10
  verts := 7
  edges := [(0, 1, 0, 5), (0, 4, 2, 0), (0, 5, 5, 3), (1, 4, 0, 1), (1, 5, 4, 5), (0, 2, 6, 2), (2, 4, 1, 2), (0, 3, 3, 8), (3, 5, 3, 4), (1, 2, 1, 9), (1, 3, 9, 4), (0, 6, 8, 6), (2, 6, 6, 7), (3, 6, 7, 8), (2, 3, 7, 9)]
  inc := [19, 22, 21, 41, 42, 35, 69, 76, 73, 14]

/-- The symmetries, on the faces. -/
def sym : Fin 6 → Fin 10 → Fin 10 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![5, 4, 3, 2, 1, 0, 8, 7, 6, 9],
    ![2, 1, 0, 8, 7, 6, 5, 4, 3, 9],
    ![6, 7, 8, 0, 1, 2, 3, 4, 5, 9],
    ![3, 4, 5, 6, 7, 8, 0, 1, 2, 9],
    ![8, 7, 6, 5, 4, 3, 2, 1, 0, 9]]

/-- The number of the inverse. -/
def inv : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]

/-- The symmetries, on the vertices. -/
def vsym : Fin 6 → Fin 7 → Fin 7 :=
  ![![0, 1, 2, 3, 4, 5, 6],
    ![0, 1, 3, 2, 5, 4, 6],
    ![0, 2, 1, 3, 4, 6, 5],
    ![0, 2, 3, 1, 6, 4, 5],
    ![0, 3, 1, 2, 5, 6, 4],
    ![0, 3, 2, 1, 6, 5, 4]]

def symPerm (t : Fin 6) : Equiv.Perm (Fin 10) :=
  ⟨sym t, sym (inv t), by revert t; decide +kernel, by revert t; decide +kernel⟩

def vsymPerm (t : Fin 6) : Equiv.Perm (Fin 7) :=
  ⟨vsym t, vsym (inv t), by revert t; decide +kernel, by revert t; decide +kernel⟩

theorem isFaceSymmetry (t : Fin 6) : IsFaceSymmetry tricappedTetrahedron (symPerm t) :=
  ⟨vsymPerm t, by revert t; decide +kernel⟩

/-- The triple of faces to which the others are compared. -/
abbrev ref : Fin 10 × Fin 10 × Fin 10 := (0, 1, 2)

/-- The lists of the lemmas. The last one is the pattern. -/
def cores : List (List (Fin 10 × Fin 10 × Fin 10 × Bool)) :=
  [[(0, 1, 6, false)],
   [(0, 8, 9, false)],
   [(0, 7, 9, false), (5, 7, 9, true)],
   [(0, 1, 7, true), (2, 4, 9, true), (5, 7, 9, true)],
   cutBoxPattern]

def core (k : ℕ) : List (Fin 10 × Fin 10 × Fin 10 × Bool) := cores.getD k []

/-- The use of a lemma, by its number. -/
def mk (d : Fin 6 × ℕ × Bool) : LemmaUse 10 := (sym d.1, core d.2.1, d.2.2)

/-- In a solid that is not locally Rupert, the triples of each of the first `m` lists do not all turn as in the list. -/
def Known (m : ℕ) : Prop :=
  ∀ k < m, ∀ (p : Fin 7 → ℝ³) (a : Fin 10 → ℝ³ →ᵃ[ℝ] ℝ), Stuck tricappedTetrahedron p a → ¬ ∀ x ∈ core k, TurnsAs a ref x

theorem known0 : Known 0 := fun k h => absurd h (Nat.not_lt_zero k)

theorem Known.image {m : ℕ} (K : Known m) {k : ℕ} (hk : k < m) {p : Fin 7 → ℝ³} {a : Fin 10 → ℝ³ →ᵃ[ℝ] ℝ} (h : Stuck tricappedTetrahedron p a)
    (t : Fin 6) : ¬ ∀ x ∈ core k, TurnsAs (a ∘ sym t) ref x := by
  obtain ⟨q, hq⟩ := h.comp (isFaceSymmetry t)
  exact K k hk q _ hq

theorem ok_of_all {m : ℕ} {uses : List (Fin 6 × ℕ × Bool)} (hu : (uses.all fun d => Nat.blt d.2.1 m && (mk d).ok ref) = true) :
    ((uses.map mk).all fun u => u.ok ref) = true := by
  simp only [List.all_eq_true, List.mem_map, Bool.and_eq_true] at hu ⊢
  rintro _ ⟨d, hd, rfl⟩
  exact (hu d hd).2

/-- The next lemma. -/
theorem Known.next {m : ℕ} (K : Known m) (rules : List LevelRule) (uses : List (Fin 6 × ℕ × Bool)) (hok : levelCertOK type rules = true)
    (hu : (uses.all fun d => Nat.blt d.2.1 m && (mk d).ok ref) = true) (hA : ((core m).all fun x => distinct x.1 x.2.1 x.2.2.1) = true)
    (hun : ∀ ρ : ℕ → Bool, ¬ ∀ cl ∈ rules.map (LevelRule.clause type) ++ ((uses.map mk).map (LemmaUse.clause ref) ++ (core m).map (assumed ref true)),
      SatCl ρ cl) : Known (m + 1) := by
  intro k hk p a h hL
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · exact K k hk p a h hL
  refine false_of_lemmaCert type rules ref (uses.map mk) (core k) true (by decide +kernel) (by decide) (by decide +kernel) hok (by decide +kernel)
    (ok_of_all hu) hA hun h (fun u hu' => ?_) hL
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hu'
  simp only [List.all_eq_true, Bool.and_eq_true] at hu
  exact K.image (lt_of_blt (hu d hd).1) h d.1

/-- The last step: the images of the list `m` are excluded by assumption. -/
theorem Known.last {m : ℕ} (K : Known m) (rules : List LevelRule) (uses : List (Fin 6 × ℕ × Bool)) (hok : levelCertOK type rules = true)
    (hu : (uses.all fun d => Nat.blt d.2.1 (m + 1) && (mk d).ok ref) = true)
    (hun : ∀ ρ : ℕ → Bool, ¬ ∀ cl ∈ rules.map (LevelRule.clause type) ++ ((uses.map mk).map (LemmaUse.clause ref) ++ [].map (assumed ref true)),
      SatCl ρ cl) {p : Fin 7 → ℝ³} {a : Fin 10 → ℝ³ →ᵃ[ℝ] ℝ} (h : Stuck tricappedTetrahedron p a)
    (hp : ∀ t, ¬ ∀ x ∈ core m, TurnsAs (a ∘ sym t) ref x) : False := by
  refine false_of_lemmaCert type rules ref (uses.map mk) [] true (by decide +kernel) (by decide) (by decide +kernel) hok (by decide +kernel)
    (ok_of_all hu) rfl hun h (fun u hu' => ?_) (by simp)
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hu'
  simp only [List.all_eq_true, Bool.and_eq_true] at hu
  rcases Nat.lt_succ_iff_lt_or_eq.1 (lt_of_blt (hu d hd).1) with h1 | h1
  · exact K.image h1 h d.1
  · simpa only [mk, h1] using hp d.1

end Minimality.SignCert.T30Outside
