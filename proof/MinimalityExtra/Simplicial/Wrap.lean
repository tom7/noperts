module

public import Minimality.Classify
public import MinimalityExtra.Simplicial.Types

@[expose] public section

/-!
# Gift wrapping seven points: the certificate checker

Seven points in convex position are given such that every facet of their hull is a triangle. We
find all the possible lists of facets by *gift wrapping*. Start with one facet. On the other side of
each edge of a known facet there is another facet (`Facet.exists_adjacent`), and we distinguish
cases by its third vertex. A vertex that has not occurred before gets the next free label, which is
no loss of generality.

`Cert` is the tree of these cases, and `check` verifies it. A case ends in one of two ways:
* The known facets are the ten faces of one of the types 30 to 34, after a relabelling.
* The known facets are impossible. A facet `abc` determines the orientation of the four tetrahedra
  `abcl`, and these signs contradict each other, or a Grassmann–Plücker relation, or convex position.
  The last happens if the facets found so far close up without containing all the points. Then a few
  more signs have to be distinguished (`SignTree`).

`check_sound` proves that a tree that passes covers all the cases. Euler's formula is not used.
The signs are those of `Minimality/ClassifySigns.lean`.
-/

namespace Simplicial

open Minimality Minimality.Classify

/-! ### The geometry -/

/-- What is used of the seven points. -/
structure Geo (y : Fin 7 → ℝ³) : Prop where
  /-- No point lies in a tetrahedron of four others. -/
  hull : ∀ v a b c d : Fin 7, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
    y v ∉ convexHull ℝ {y a, y b, y c, y d}
  /-- A plane through three of the points with all the points on one side contains no fourth. -/
  simp : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c → (∀ l, 0 ≤ D y a b c l) →
    ∀ l, l ≠ a → l ≠ b → l ≠ c → D y a b c l ≠ 0

theorem Geo.comp {y : Fin 7 → ℝ³} (hG : Geo y) (e : Equiv.Perm (Fin 7)) : Geo (y ∘ e) where
  hull v a b c d ha hb hc hd := hG.hull (e v) (e a) (e b) (e c) (e d) (e.injective.ne ha)
    (e.injective.ne hb) (e.injective.ne hc) (e.injective.ne hd)
  simp a b c hab hac hbc h l ha hb hc := hG.simp (e a) (e b) (e c) (e.injective.ne hab)
    (e.injective.ne hac) (e.injective.ne hbc)
    (fun m => by simpa [D] using h (e.symm m)) (e l) (e.injective.ne ha) (e.injective.ne hb)
    (e.injective.ne hc)

/-- The triangle `f` is a facet: the other four points are strictly on its positive side. -/
def Facet (y : Fin 7 → ℝ³) (f : Fin 7 × Fin 7 × Fin 7) : Prop :=
  ∀ l, l ≠ f.1 → l ≠ f.2.1 → l ≠ f.2.2 → 0 < D y f.1 f.2.1 f.2.2 l

theorem D_cycle (y : Fin 7 → ℝ³) (a b c l : Fin 7) : D y b c a l = D y a b c l := by
  simp only [D, det4_eq]; ring

theorem Facet.cycle {y : Fin 7 → ℝ³} {a b c : Fin 7} (h : Facet y (a, b, c)) :
    Facet y (b, c, a) :=
  fun l hb hc ha => by rw [D_cycle]; exact h l ha hb hc

theorem Facet.comp {y : Fin 7 → ℝ³} (e : Equiv.Perm (Fin 7)) {a b c : Fin 7}
    (h : Facet y (e a, e b, e c)) : Facet (y ∘ e) (a, b, c) :=
  fun l ha hb hc => h (e l) (e.injective.ne ha) (e.injective.ne hb) (e.injective.ne hc)

/-- **Gift wrapping**: beyond the edge `ab` of the facet `abc` there is a facet `bal`. Among the
planes through `ab` and another point it is the one that is reached first by a rotation. -/
theorem Facet.exists_adjacent {y : Fin 7 → ℝ³} (hG : Geo y) {a b c : Fin 7} (hab : a ≠ b)
    (h : Facet y (a, b, c)) :
    ∃ l, l ≠ a ∧ l ≠ b ∧ Facet y (b, a, l) := by
  classical
  obtain ⟨m₀, ha₀, hb₀, hc₀⟩ : ∃ m : Fin 7, m ≠ a ∧ m ≠ b ∧ m ≠ c :=
    (by decide : ∀ a b c : Fin 7, ∃ m, m ≠ a ∧ m ≠ b ∧ m ≠ c) a b c
  have hf : ∀ m, m ≠ a → m ≠ b → m ≠ c → 0 < D y a b c m := h
  obtain ⟨l, hl, hmin⟩ := (Finset.univ.filter fun m => m ≠ a ∧ m ≠ b ∧ m ≠ c).exists_min_image
    (fun m => D y b a m₀ m / D y a b c m) ⟨m₀, by simp [ha₀, hb₀, hc₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl hmin
  obtain ⟨la, lb, lc⟩ := hl
  have key : ∀ m, D y a b c m₀ * D y b a l m =
      D y a b c l * D y b a m₀ m - D y a b c m * D y b a m₀ l := fun m => by
    simp only [D, det4_eq]; ring
  have hnn : ∀ m, 0 ≤ D y b a l m := by
    intro m
    by_cases ma : m = a
    · exact ma ▸ le_of_eq (by simp only [D, det4_eq]; ring)
    by_cases mb : m = b
    · exact mb ▸ le_of_eq (by simp only [D, det4_eq]; ring)
    by_cases mc : m = c
    · have : D y b a l m = D y a b c l := by rw [mc]; simp only [D, det4_eq]; ring
      exact this ▸ (hf l la lb lc).le
    have h1 := (div_le_div_iff₀ (hf l la lb lc) (hf m ma mb mc)).mp (hmin m ⟨ma, mb, mc⟩)
    refine nonneg_of_mul_nonneg_right ?_ (hf m₀ ha₀ hb₀ hc₀)
    rw [key]
    linarith
  exact ⟨l, la, lb, fun m mb ma ml => lt_of_le_of_ne (hnn m)
    (hG.simp b a l hab.symm lb.symm la.symm hnn m mb ma ml).symm⟩

/-! ### Signs -/

/-- The orientation signs of the points. -/
noncomputable def sgn (y : Fin 7 → ℝ³) (i : Fin 35) : SignType :=
  SignType.sign (D y (Classify.quad i).1 (Classify.quad i).2.1 (Classify.quad i).2.2.1
    (Classify.quad i).2.2.2)

theorem fsg_sgn (y : Fin 7 → ℝ³) (a b c d : Fin 7) :
    fsg (sgn y) a b c d = SignType.sign (D y a b c d) := by
  rw [fsg, sgn, D_lookup y a b c d, sign_mul, sign_coe_signType]

/-- Four more signs are known: those of the facet `f` with the other points. -/
def addSign (f : Fin 7 × Fin 7 × Fin 7) (P : PSig) (m : Fin 7) : PSig :=
  if m = f.1 ∨ m = f.2.1 ∨ m = f.2.2 then P
  else Function.update P (lookup f.1 f.2.1 f.2.2 m).1 (some (lookup f.1 f.2.1 f.2.2 m).2)

/-- The signs that are known from the facets in the list `L`. -/
def signs (L : List (Fin 7 × Fin 7 × Fin 7)) : PSig :=
  L.foldr (fun f P => (List.finRange 7).foldl (addSign f) P) fun _ => none

theorem ext_addSign {y : Fin 7 → ℝ³} {f : Fin 7 × Fin 7 × Fin 7} (hf : Facet y f) {P : PSig}
    (hP : Ext P (sgn y)) (m : Fin 7) : Ext (addSign f P m) (sgn y) := by
  unfold addSign
  split_ifs with h
  · exact hP
  · simp only [not_or] at h
    have h1 := fsg_sgn y f.1 f.2.1 f.2.2 m
    rw [sign_pos (hf m h.1 h.2.1 h.2.2), fsg] at h1
    have h2 : ∀ e s : SignType, e * s = 1 → e = s := by decide
    rw [h2 _ _ h1]
    exact hP.update _

theorem ext_signs {y : Fin 7 → ℝ³} :
    ∀ {L : List (Fin 7 × Fin 7 × Fin 7)}, (∀ f ∈ L, Facet y f) → Ext (signs L) (sgn y)
  | [], _ => fun _ _ h => by simp [signs] at h
  | f :: L, h => by
    have hf := h f List.mem_cons_self
    have key : ∀ (l : List (Fin 7)) (P : PSig), Ext P (sgn y) →
        Ext (l.foldl (addSign f) P) (sgn y) := by
      intro l
      induction l with
      | nil => exact fun _ hP => hP
      | cons m l ih => exact fun P hP => ih _ (ext_addSign hf hP m)
    exact key _ _ (ext_signs fun g hg => h g (List.mem_cons_of_mem f hg))

/-- A proof that some signs contradict each other. -/
inductive SignTree where
  /-- distinguish the values `-`, `0`, `+` of the sign `v` -/
  | br (v : Fin 35) (n z p : SignTree)
  /-- a violated Grassmann–Plücker relation -/
  | gp (x y a b c d : Fin 7)
  /-- the point `v` in the tetrahedron `abcd` -/
  | tet (v a b c d : Fin 7)

def SignTree.check : SignTree → PSig → Bool
  | .br v n z p, P => n.check (Function.update P v (some .neg)) &&
      z.check (Function.update P v (some .zero)) && p.check (Function.update P v (some .pos))
  | .gp x y a b c d, P => gpLeaf P x y a b c d
  | .tet v a b c d, P => tetLeaf P v a b c d

theorem SignTree.check_sound {y : Fin 7 → ℝ³} (hG : Geo y) :
    ∀ (t : SignTree) {P : PSig}, Ext P (sgn y) → ¬ t.check P = true
  | .br v n z p, P, hE, hc => by
    simp only [check, Bool.and_eq_true] at hc
    have hE' := hE.update v
    cases hv : sgn y v with
    | neg => exact n.check_sound hG (hv ▸ hE') hc.1.1
    | zero => exact z.check_sound hG (hv ▸ hE') hc.1.2
    | pos => exact p.check_sound hG (hv ▸ hE') hc.2
  | .gp .., _, hE, hc => gpLeaf_sound hE (fun x z a b c d => by
      simp only [gpV, fsg_sgn, ← sign_mul, ← Left.sign_neg]
      exact viol3_sum (det4_gp y x z a b c d)) hc
  | .tet .., _, hE, hc => tetLeaf_sound hE (fun v a b c d ha hb hc hd => by
      simp only [fsg_sgn]
      exact Bool.eq_false_iff.mpr fun h => hG.hull v a b c d ha hb hc hd
        (mem_convexHull_of_tetV h)) hc

/-! ### The checker -/

/-- A tree of cases. -/
inductive Cert where
  /-- distinguish the third vertex `l` of the facet `bal` beyond the edge `ab` of the facet `abc` -/
  | w (a b c : Fin 7) (next : Fin 7 → Cert)
  /-- the known facets are those of type `30 + k`, relabelled by `π`, or of its mirror image -/
  | acc (k : Fin 5) (π : Fin 7 → Fin 7) (mirror : Bool)
  /-- the known facets are impossible -/
  | s (t : SignTree)
  /-- a case that needs no tree: its signs contradict each other at once, or its new vertex does
  not have the next free label -/
  | x

/-- `abc` is in the list, up to a rotation. -/
def isFacet (L : List (Fin 7 × Fin 7 × Fin 7)) (a b c : Fin 7) : Bool :=
  L.any fun f => f == (a, b, c) || f == (b, c, a) || f == (c, a, b)

/-- The label `l` does not occur in the list. -/
def fresh (L : List (Fin 7 × Fin 7 × Fin 7)) (l : Fin 7) : Bool :=
  L.all fun f => l != f.1 && l != f.2.1 && l != f.2.2

/-- Some point is known to be on the wrong side of `abc`. -/
def clash (L : List (Fin 7 × Fin 7 × Fin 7)) (a b c : Fin 7) : Bool :=
  (List.finRange 7).any fun m => m != a && m != b && m != c &&
    (dfd (signs L) a b c m && pv (signs L) a b c m == .neg)

/-- The certificate checker, for the list `L` of known facets. -/
def check : Cert → List (Fin 7 × Fin 7 × Fin 7) → Bool
  | .w a b c next, L => a != b && isFacet L a b c &&
      (List.finRange 7).all fun l => l == a || l == b ||
        (fresh L l && (List.finRange 7).any fun m => decide (m < l) && fresh L m) ||
        clash L b a l || check (next l) ((b, a, l) :: L)
  | .acc k π mirror, L => injB π && (faces k).all fun f =>
      bif mirror then isFacet L (π f.2.1) (π f.1) (π f.2.2)
      else isFacet L (π f.1) (π f.2.1) (π f.2.2)
  | .s t, L => t.check (signs L)
  | .x, _ => false

theorem facet_of_isFacet {y : Fin 7 → ℝ³} {L : List (Fin 7 × Fin 7 × Fin 7)}
    (hL : ∀ f ∈ L, Facet y f) {a b c : Fin 7} (h : isFacet L a b c = true) :
    Facet y (a, b, c) := by
  simp only [isFacet, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨f, hf, (rfl | rfl) | rfl⟩ := h
  · exact hL _ hf
  · exact (hL _ hf).cycle.cycle
  · exact (hL _ hf).cycle

theorem not_facet_of_clash {y : Fin 7 → ℝ³} {L : List (Fin 7 × Fin 7 × Fin 7)}
    (hL : ∀ f ∈ L, Facet y f) {a b c : Fin 7} (h : clash L a b c = true) :
    ¬ Facet y (a, b, c) := by
  intro hf
  simp only [clash, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨m, -, ⟨⟨ha, hb⟩, hc⟩, hd, hv⟩ := h
  have h1 := fsg_sgn y a b c m
  rw [fsg_of_dfd (ext_signs hL) hd, hv, sign_pos (hf m ha hb hc)] at h1
  exact absurd h1 (by decide)

theorem D_neg (y : Fin 7 → ℝ³) (a b c d : Fin 7) :
    D (fun i => -y i) a b c d = D y b a c d := by
  simp only [D, det4_eq, PiLp.neg_apply]
  ring

/-- **Soundness of the checker**: a tree that passes for the list `L` finds a type for all points
with these facets. -/
theorem check_sound : ∀ (t : Cert) {L : List (Fin 7 × Fin 7 × Fin 7)}, check t L = true →
    ∀ {y : Fin 7 → ℝ³}, Geo y → (∀ f ∈ L, Facet y f) →
      ∃ (k : Fin 5) (π : Fin 7 → Fin 7), Function.Injective π ∧ HasType k (y ∘ π)
  | .x, _, hc, _, _, _ => by simp [check] at hc
  | .s t, _, hc, _, hG, hL => (t.check_sound hG (ext_signs hL) hc).elim
  | .acc k π mirror, L, hc, y, _, hL => by
    simp only [check, Bool.and_eq_true, List.all_eq_true] at hc
    have hπ := injB_spec hc.1
    refine ⟨k, π, hπ, ?_⟩
    cases mirror
    · exact Or.inl fun f hf l h1 h2 h3 => facet_of_isFacet hL (hc.2 f hf) (π l)
        (hπ.ne h1) (hπ.ne h2) (hπ.ne h3)
    · refine Or.inr fun f hf l h1 h2 h3 => ?_
      have := facet_of_isFacet hL (hc.2 f hf) (π l) (hπ.ne h2) (hπ.ne h1) (hπ.ne h3)
      rw [← D_neg] at this
      exact this
  | .w a b c next, L, hc, y, hG, hL => by
    simp only [check, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange,
      true_implies, Bool.or_eq_true, List.any_eq_true, true_and, beq_iff_eq,
      decide_eq_true_eq] at hc
    obtain ⟨⟨hab, hf⟩, hnext⟩ := hc
    -- the edge `ab` is in the list, so its ends are not fresh
    have hold : ∀ m, fresh L m = true → m ≠ a ∧ m ≠ b := by
      intro m hm
      simp only [isFacet, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hf
      simp only [fresh, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hm
      obtain ⟨f, hfL, (rfl | rfl) | rfl⟩ := hf
      · exact ⟨(hm _ hfL).1.1, (hm _ hfL).1.2⟩
      · exact ⟨(hm _ hfL).2, (hm _ hfL).1.1⟩
      · exact ⟨(hm _ hfL).1.2, (hm _ hfL).2⟩
    -- induction on the label of the third vertex
    have key : ∀ (n : ℕ) (l : Fin 7), l.val = n → ∀ {y : Fin 7 → ℝ³}, Geo y →
        (∀ f ∈ L, Facet y f) → l ≠ a → l ≠ b → Facet y (b, a, l) →
        ∃ (k : Fin 5) (π : Fin 7 → Fin 7), Function.Injective π ∧ HasType k (y ∘ π) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro l hl y hG hL hla hlb hlf
      rcases hnext l with (((h | h) | ⟨hfl, m, hml, hfm⟩) | h) | h
      · exact absurd h hla
      · exact absurd h hlb
      · -- a smaller label is free: exchange the two
        obtain ⟨hma, hmb⟩ := hold m hfm
        have hfix : ∀ i, i ≠ l → i ≠ m → Equiv.swap l m i = i := fun i h1 h2 =>
          Equiv.swap_apply_of_ne_of_ne h1 h2
        simp only [fresh, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hfl hfm
        obtain ⟨k, π, hπ, hk⟩ := ih m.val (hl ▸ hml) m rfl (hG.comp (Equiv.swap l m))
          (fun f hf => Facet.comp _ (by
            obtain ⟨⟨h1, h2⟩, h3⟩ := hfl f hf
            obtain ⟨⟨h4, h5⟩, h6⟩ := hfm f hf
            rw [hfix _ (Ne.symm h1) (Ne.symm h4), hfix _ (Ne.symm h2) (Ne.symm h5),
              hfix _ (Ne.symm h3) (Ne.symm h6)]
            exact hL f hf)) hma hmb
          (Facet.comp _ (by
            rw [hfix _ hlb.symm hmb.symm, hfix _ hla.symm hma.symm, Equiv.swap_apply_right]
            exact hlf))
        exact ⟨k, Equiv.swap l m ∘ π, (Equiv.injective _).comp hπ, hk⟩
      · exact absurd hlf (not_facet_of_clash hL h)
      · exact check_sound (next l) h hG (List.forall_mem_cons.mpr ⟨hlf, hL⟩)
    obtain ⟨l, hla, hlb, hlf⟩ := (facet_of_isFacet hL hf).exists_adjacent hG hab
    exact key l.val l rfl hG hL hla hlb hlf

end Simplicial

end
