module

public import MinimalityExtra.LevelCertLemmas

/-!
# Bipyramids over a pentagon: the list of lemmas
-/

@[expose] public section

set_option maxRecDepth 100000
open Finset MinimalityExtra Minimality.SAT.Checker
namespace Minimality.SignCert.T33Outside

/-- The type, with its edges. -/
def type : CombType where
  faces := 10
  verts := 7
  edges := [(0, 1, 0, 5), (0, 5, 4, 0), (0, 6, 5, 9), (1, 5, 0, 1), (1, 6, 6, 5), (0, 4, 9, 4), (4, 5, 3, 4), (4, 6, 9, 8), (1, 2, 1, 6), (2, 5, 1, 2), (2, 6, 7, 6), (3, 4, 3, 8), (3, 5, 2, 3), (3, 6, 8, 7), (2, 3, 2, 7)]
  inc := [35, 38, 44, 56, 49, 67, 70, 76, 88, 81]

/-- The symmetries, on the faces. -/
def sym : Fin 20 → Fin 10 → Fin 10 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    ![5, 6, 7, 8, 9, 0, 1, 2, 3, 4],
    ![4, 3, 2, 1, 0, 9, 8, 7, 6, 5],
    ![9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
    ![0, 4, 3, 2, 1, 5, 9, 8, 7, 6],
    ![5, 9, 8, 7, 6, 0, 4, 3, 2, 1],
    ![1, 2, 3, 4, 0, 6, 7, 8, 9, 5],
    ![6, 7, 8, 9, 5, 1, 2, 3, 4, 0],
    ![1, 0, 4, 3, 2, 6, 5, 9, 8, 7],
    ![6, 5, 9, 8, 7, 1, 0, 4, 3, 2],
    ![2, 3, 4, 0, 1, 7, 8, 9, 5, 6],
    ![7, 8, 9, 5, 6, 2, 3, 4, 0, 1],
    ![2, 1, 0, 4, 3, 7, 6, 5, 9, 8],
    ![7, 6, 5, 9, 8, 2, 1, 0, 4, 3],
    ![3, 4, 0, 1, 2, 8, 9, 5, 6, 7],
    ![8, 9, 5, 6, 7, 3, 4, 0, 1, 2],
    ![4, 0, 1, 2, 3, 9, 5, 6, 7, 8],
    ![9, 5, 6, 7, 8, 4, 0, 1, 2, 3],
    ![3, 2, 1, 0, 4, 8, 7, 6, 5, 9],
    ![8, 7, 6, 5, 9, 3, 2, 1, 0, 4]]

/-- The number of the inverse. -/
def inv : Fin 20 → Fin 20 := ![0, 1, 2, 3, 4, 5, 16, 17, 8, 9, 14, 15, 12, 13, 10, 11, 6, 7, 18, 19]

/-- The symmetries, on the vertices. -/
def vsym : Fin 20 → Fin 7 → Fin 7 :=
  ![![0, 1, 2, 3, 4, 5, 6],
    ![0, 1, 2, 3, 4, 6, 5],
    ![0, 4, 3, 2, 1, 5, 6],
    ![0, 4, 3, 2, 1, 6, 5],
    ![1, 0, 4, 3, 2, 5, 6],
    ![1, 0, 4, 3, 2, 6, 5],
    ![1, 2, 3, 4, 0, 5, 6],
    ![1, 2, 3, 4, 0, 6, 5],
    ![2, 1, 0, 4, 3, 5, 6],
    ![2, 1, 0, 4, 3, 6, 5],
    ![2, 3, 4, 0, 1, 5, 6],
    ![2, 3, 4, 0, 1, 6, 5],
    ![3, 2, 1, 0, 4, 5, 6],
    ![3, 2, 1, 0, 4, 6, 5],
    ![3, 4, 0, 1, 2, 5, 6],
    ![3, 4, 0, 1, 2, 6, 5],
    ![4, 0, 1, 2, 3, 5, 6],
    ![4, 0, 1, 2, 3, 6, 5],
    ![4, 3, 2, 1, 0, 5, 6],
    ![4, 3, 2, 1, 0, 6, 5]]

def symPerm (t : Fin 20) : Equiv.Perm (Fin 10) :=
  ⟨sym t, sym (inv t), by revert t; decide +kernel, by revert t; decide +kernel⟩

def vsymPerm (t : Fin 20) : Equiv.Perm (Fin 7) :=
  ⟨vsym t, vsym (inv t), by revert t; decide +kernel, by revert t; decide +kernel⟩

theorem isFaceSymmetry (t : Fin 20) : IsFaceSymmetry pentagonBipyramid (symPerm t) :=
  ⟨vsymPerm t, by revert t; decide +kernel⟩

/-- The triple of faces to which the others are compared. -/
abbrev ref : Fin 10 × Fin 10 × Fin 10 := (0, 1, 2)

/-- The lists of the lemmas. The last one is the pattern. -/
def cores : List (List (Fin 10 × Fin 10 × Fin 10 × Bool)) :=
  [[(0, 2, 6, true)],
   [(0, 1, 7, false), (0, 1, 8, true), (0, 2, 5, false), (0, 3, 5, true), (0, 4, 7, false), (0, 4, 8, true)],
   [(0, 1, 7, true), (1, 4, 9, false), (3, 5, 9, true)],
   [(0, 1, 7, true), (1, 3, 6, true), (3, 4, 6, false), (3, 6, 8, true)],
   [(0, 1, 7, true), (1, 2, 5, false), (1, 7, 9, true), (2, 4, 7, true), (3, 6, 7, true)],
   [(0, 1, 7, true), (1, 4, 9, false), (3, 5, 8, true)],
   [(0, 1, 7, true), (1, 6, 8, false), (3, 6, 8, false)],
   [(0, 1, 7, true), (0, 2, 9, false), (0, 4, 8, false), (2, 4, 9, false), (4, 5, 7, true)],
   [(0, 1, 7, false), (0, 3, 5, false), (1, 5, 8, true), (2, 5, 8, false), (4, 5, 6, true)],
   [(0, 1, 7, true), (0, 2, 5, true), (0, 3, 7, true)],
   [(0, 2, 5, true), (0, 2, 7, true), (1, 3, 6, true)],
   [(0, 1, 7, false), (0, 1, 8, false), (0, 2, 5, false), (0, 2, 8, true), (0, 3, 5, true), (0, 4, 7, false), (1, 7, 8, true)],
   [(0, 1, 7, false), (0, 1, 8, false), (0, 2, 5, true), (0, 2, 8, true), (3, 5, 7, true)],
   [(0, 1, 7, true), (0, 2, 7, false), (2, 5, 7, true), (2, 7, 9, true), (4, 6, 7, false)],
   [(0, 1, 7, true), (0, 1, 9, true)],
   [(0, 1, 7, true), (0, 5, 7, false), (1, 7, 9, true), (2, 3, 6, true)],
   [(0, 1, 7, true), (3, 5, 8, true), (4, 7, 9, false)],
   [(0, 1, 7, false), (1, 3, 9, false), (1, 4, 6, false), (1, 4, 9, false)],
   [(0, 1, 7, false), (1, 3, 8, false), (1, 4, 6, false), (1, 4, 9, false)],
   [(0, 1, 7, true), (0, 2, 5, true), (0, 3, 6, true), (1, 2, 8, false)],
   [(0, 1, 7, true), (0, 1, 8, false), (0, 2, 5, true), (1, 3, 8, true)],
   [(0, 1, 7, true), (0, 2, 7, false), (0, 2, 9, false), (2, 4, 5, false), (2, 4, 7, false)],
   [(0, 1, 7, true), (0, 3, 6, true), (0, 6, 8, false), (1, 7, 8, true)],
   [(0, 1, 7, false), (0, 2, 5, false), (2, 4, 7, true), (2, 4, 9, true)],
   [(0, 1, 7, true), (1, 3, 5, true), (1, 3, 9, false), (1, 4, 6, true), (1, 6, 9, false)],
   [(0, 1, 7, true), (1, 2, 8, false), (2, 4, 5, false), (2, 7, 9, false)],
   [(0, 1, 7, true), (0, 7, 8, false), (2, 5, 7, true), (2, 7, 9, true), (3, 5, 7, false), (4, 5, 7, false)],
   [(0, 1, 7, true), (1, 2, 8, false), (1, 2, 9, true), (1, 3, 6, false), (1, 4, 6, true)],
   [(0, 1, 7, true), (1, 2, 5, true), (1, 3, 8, true)],
   [(0, 1, 7, true), (0, 2, 9, true), (1, 3, 6, true), (1, 4, 9, false)],
   [(0, 1, 7, true), (0, 2, 5, true), (3, 6, 9, false)],
   [(0, 1, 7, false), (0, 3, 5, false), (0, 3, 8, false), (3, 6, 9, true)],
   [(0, 1, 7, false), (0, 1, 8, true), (0, 3, 6, true), (0, 3, 7, false), (2, 3, 9, false), (3, 6, 8, true)],
   [(0, 2, 5, true), (0, 3, 7, true), (1, 3, 6, true)],
   [(0, 1, 7, false), (0, 1, 8, false), (0, 2, 5, false), (0, 2, 9, true), (0, 3, 5, true), (0, 3, 6, false), (0, 8, 9, true), (1, 3, 5, true)],
   [(0, 2, 5, true), (0, 3, 7, true), (2, 4, 6, false), (2, 6, 9, true)],
   [(0, 1, 7, true), (0, 2, 5, false), (1, 2, 8, false), (2, 4, 5, false), (2, 5, 7, true)],
   [(0, 1, 7, true), (0, 7, 9, false), (2, 7, 9, true), (3, 5, 7, false), (3, 6, 7, true), (4, 5, 7, false)],
   [(0, 1, 7, true), (1, 3, 9, true), (2, 3, 6, false), (4, 7, 9, false)],
   [(0, 1, 7, true), (2, 5, 7, false), (2, 8, 9, true), (4, 5, 7, false)],
   [(0, 1, 7, true), (1, 5, 8, false), (2, 8, 9, true), (4, 6, 7, false)],
   [(0, 1, 7, true), (0, 7, 8, false), (1, 6, 9, false), (2, 7, 9, false)],
   [(0, 1, 7, true), (0, 2, 9, true), (0, 3, 5, true), (1, 2, 8, false), (2, 3, 5, true), (2, 4, 7, false)],
   [(0, 1, 7, false), (1, 3, 9, false), (1, 4, 6, false), (1, 4, 8, false)],
   [(0, 1, 7, true), (1, 4, 6, false), (2, 4, 6, false)],
   [(0, 1, 7, true), (1, 2, 5, false), (1, 2, 8, false), (1, 3, 5, true), (1, 3, 9, true), (1, 4, 6, true)],
   [(0, 2, 5, true), (1, 4, 7, true), (2, 4, 5, true), (4, 7, 9, false)],
   [(0, 1, 8, true), (0, 2, 7, false), (0, 5, 7, false), (2, 4, 9, true)],
   [(0, 1, 7, true), (0, 3, 8, true), (1, 3, 9, true), (1, 4, 6, true), (2, 4, 9, true)],
   [(0, 1, 7, true), (1, 5, 8, false), (3, 5, 8, false), (4, 6, 7, false)],
   [(0, 1, 7, true), (1, 4, 6, false), (3, 5, 9, true)],
   [(0, 1, 7, true), (0, 4, 6, true), (3, 4, 5, true)],
   [(0, 1, 7, true), (1, 6, 8, false), (2, 3, 6, false), (3, 6, 7, true)],
   [(0, 2, 5, true), (1, 3, 6, true)],
   roofPattern]

def core (k : ℕ) : List (Fin 10 × Fin 10 × Fin 10 × Bool) := cores.getD k []

/-- The use of a lemma, by its number. -/
def mk (d : Fin 20 × ℕ × Bool) : LemmaUse 10 := (sym d.1, core d.2.1, d.2.2)

/-- In a solid that is not locally Rupert, the triples of each of the first `m` lists do not all turn as in the list. -/
def Known (m : ℕ) : Prop :=
  ∀ k < m, ∀ (p : Fin 7 → ℝ³) (a : Fin 10 → ℝ³ →ᵃ[ℝ] ℝ), Stuck pentagonBipyramid p a → ¬ ∀ x ∈ core k, TurnsAs a ref x

theorem known0 : Known 0 := fun k h => absurd h (Nat.not_lt_zero k)

theorem Known.image {m : ℕ} (K : Known m) {k : ℕ} (hk : k < m) {p : Fin 7 → ℝ³} {a : Fin 10 → ℝ³ →ᵃ[ℝ] ℝ} (h : Stuck pentagonBipyramid p a)
    (t : Fin 20) : ¬ ∀ x ∈ core k, TurnsAs (a ∘ sym t) ref x := by
  obtain ⟨q, hq⟩ := h.comp (isFaceSymmetry t)
  exact K k hk q _ hq

theorem ok_of_all {m : ℕ} {uses : List (Fin 20 × ℕ × Bool)} (hu : (uses.all fun d => Nat.blt d.2.1 m && (mk d).ok ref) = true) :
    ((uses.map mk).all fun u => u.ok ref) = true := by
  simp only [List.all_eq_true, List.mem_map, Bool.and_eq_true] at hu ⊢
  rintro _ ⟨d, hd, rfl⟩
  exact (hu d hd).2

/-- The next lemma. -/
theorem Known.next {m : ℕ} (K : Known m) (rules : List LevelRule) (uses : List (Fin 20 × ℕ × Bool)) (hok : levelCertOK type rules = true)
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
theorem Known.last {m : ℕ} (K : Known m) (rules : List LevelRule) (uses : List (Fin 20 × ℕ × Bool)) (hok : levelCertOK type rules = true)
    (hu : (uses.all fun d => Nat.blt d.2.1 (m + 1) && (mk d).ok ref) = true)
    (hun : ∀ ρ : ℕ → Bool, ¬ ∀ cl ∈ rules.map (LevelRule.clause type) ++ ((uses.map mk).map (LemmaUse.clause ref) ++ [].map (assumed ref true)),
      SatCl ρ cl) {p : Fin 7 → ℝ³} {a : Fin 10 → ℝ³ →ᵃ[ℝ] ℝ} (h : Stuck pentagonBipyramid p a)
    (hp : ∀ t, ¬ ∀ x ∈ core m, TurnsAs (a ∘ sym t) ref x) : False := by
  refine false_of_lemmaCert type rules ref (uses.map mk) [] true (by decide +kernel) (by decide) (by decide +kernel) hok (by decide +kernel)
    (ok_of_all hu) rfl hun h (fun u hu' => ?_) (by simp)
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hu'
  simp only [List.all_eq_true, Bool.and_eq_true] at hu
  rcases Nat.lt_succ_iff_lt_or_eq.1 (lt_of_blt (hu d hd).1) with h1 | h1
  · exact K.image h1 h d.1
  · simpa only [mk, h1] using hp d.1

end Minimality.SignCert.T33Outside
