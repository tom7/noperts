module

public import MinimalityExtra.TenOpenCases.Facts

/-!
# The family of the Septopert is the only one with at most seven vertices, if and only if ten cases are true

The proof of `SeptopertFamilyIsUniqueFromTenCases`. The ten cases are in `CappedOctahedron.Statements15`. None of them is proved. `global_case` is about solids without a wrong sign, and `local_case` about the others.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.CappedOctahedronCases

open MinimalityExtra

variable {p : Fin 3 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ}

theorem global_case (O : TenOpenCases) (T : RemainingSolid p q n c) (hn : Positive n) : IsRupert (tipAndTwoTriangles p q) := by
  by_contra hR
  have S : Chart p q n c := ⟨T.independent, T.faces⟩
  have hL := T.not_locally
  obtain ⟨P, t, hP, hl⟩ := S.exists_point hn hL
  have R := (hl hR).remaining S T hn hP
  by_cases h0 : t = 0
  · subst h0
    obtain rfl : p = P := funext fun l => by rw [hP.edge l]; simp
    have hs := S.sum_gt hL hn hP.right
    by_cases h : ∀ a b, ‖p a‖ = ‖p b‖
    · obtain ⟨b1, b2⟩ := S.equal_lengths hL hn hP.right h
      exact hR (O.equalLengths p q n c R h hs b1 b2 fun i j k => S.six_products hL hn hP.right h)
    · push Not at h
      exact hR (O.unequalLengths p q n c R h hs)
  by_cases h : ∀ l, 0 ≤ t l
  · exact hR (O.lowTip p q n c P t R h h0)
  · push Not at h
    obtain ⟨l, h⟩ := h
    exact hR (O.negativeTip p q n c P t R l h fun m hm => (hP.one_negative h0 m l hm).resolve_right h.not_gt)

/-- The patterns of the entries that are at least `1`. -/
theorem patterns : ∀ e : Fin 3 → Fin 3 → Bool, (∀ i j, i ≠ j → e i j = false) ∨ (∃ i j, i ≠ j ∧ e i j = true ∧ ∀ l m, l ≠ m → (l, m) ≠ (i, j) → e l m = false) ∨ (∃ i j, i ≠ j ∧ e i j = true ∧ e j i = true) ∨
    (∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ e j i = false ∧ e k i = false ∧ e k j = false ∧ (e i j = true ∧ e i k = true ∨ e i j = true ∧ e j k = true ∨ e i k = true ∧ e j k = true)) ∨
    ∃ π : Equiv.Perm (Fin 3), (∀ l, e (π l) (π (l + 1)) = true) ∧ ∀ l, e (π (l + 1)) (π l) = false := by decide +kernel

theorem local_case (O : TenOpenCases) (X : RemainingSolid p q n c) (hn : ¬ Positive n) : IsRupert (tipAndTwoTriangles p q) := by
  by_contra hR
  have S : Chart p q n c := ⟨X.independent, X.faces⟩
  have hL := X.not_locally
  have hn' : ∃ i l, i ≠ l ∧ n i l ≤ 0 := by unfold Positive at hn; push Not at hn; exact hn
  have W := S.with_wrong_sign X hR hn'
  rcases X.sum_le.eq_or_lt with hs | hs
  · exact hR (O.commonDirection p q n c W hs (S.exists_large_coordinate hL hs hn') (S.heights hL hs))
  have T : ∀ {i j}, decide (1 ≤ entry q c i j) = true → 1 ≤ entry q c i j := of_decide_eq_true
  have F : ∀ {i j}, decide (1 ≤ entry q c i j) = false → entry q c i j < 1 := fun h => not_le.1 (of_decide_eq_false h)
  rcases patterns fun i j => decide (1 ≤ entry q c i j) with h | ⟨i, j, h1, h2, h3⟩ | ⟨i, j, h1, h2, h3⟩ | ⟨i, j, k, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨π, h1, h2⟩
  · by_cases hq : ∀ i j, i ≠ j → q i j < 1
    · obtain ⟨i, j, h1, h2⟩ := hn'
      by_cases h3 : ∀ l m, l ≠ m → (l, m) ≠ (i, j) → 0 < n l m
      · obtain ⟨k, hjk, hik⟩ := third h1
        obtain ⟨h, hh⟩ := EdgeShadowRules.top_exists S.shape
        exact hR (O.oneWrongSign p q n c X hs hq i j k h1 hjk hik h2 h3 h hh (S.one_wrong_sign hL hq h1 hjk hik h2 h3 hh))
      · push Not at h3
        obtain ⟨k, l, h3, h4, h5⟩ := h3
        exact hR (O.severalWrongSigns p q n c X hs hq i j k l h1 h3 h4.symm h2 h5)
    · push Not at hq
      obtain ⟨i, j, h1, h2⟩ := hq
      exact hR (O.largeCoordinate p q n c W hs (fun i j hij => F (h i j hij)) i j h1 h2)
  · exact hR (O.oneLargeEntry p q n c W hs i j h1 (T h2) fun l m h4 h5 => F (h3 l m h4 h5))
  · obtain ⟨k, hjk, hik⟩ := third h1
    rcases (T h2).eq_or_lt with h4 | h4
    · exact hL (TiePair.tie_in_a_pair S.independent S.shape h1 hjk hik h4.symm (T h3))
    rcases (T h3).eq_or_lt with h5 | h5
    · exact hL (TiePair.tie_in_a_pair S.independent S.shape h1.symm hik hjk h5.symm (T h2))
    · exact hL (ReciprocalPair.pair S.independent S.shape h1 h4 h5)
  · have L := S.large hL hs h1 h2 h3 (F h4) (F h5) (F h6) (by rcases h7 with h | h | h; exacts [.inl (T h.2), .inr (T h.2), .inl (T h.1)])
    exact hR (O.severalLargeEntries p q n c W hs i j k h1 h2 h3 (F h4) (F h5) (F h6) (h7.imp (fun h => ⟨T h.1, T h.2⟩) (Or.imp (fun h => ⟨T h.1, T h.2⟩) fun h => ⟨T h.1, T h.2⟩))
      (fun h => (L h).1) (fun h => (L h).2.1) fun h => (L h).2.2)
  · obtain ⟨g, hg⟩ := EdgeShadowRules.top_exists S.shape
    exact hL (SixVertices.cycle_every S.independent S.shape hg (fun l => T (h1 l)) fun l => (F (h2 l)).le).self

/-- **Every octahedron with one capped face is Rupert or in the family**, if the ten cases are true. -/
theorem rupert_or_threefold (O : TenOpenCases) : ∀ W : Finset ℝ³, IsCappedOctahedron W → IsRupert W ∨ IsSimilarToAThreefoldSolid W := by
  intro W hW
  by_contra! h
  obtain ⟨hR, hF⟩ := h
  obtain ⟨v, p, q, n, c, rfl, S⟩ := exists_chart hW
  have hV := isCappedOctahedron_translate v hW
  have hR' : ¬ IsRupert (tipAndTwoTriangles p q) := fun h => hR (Noperts.isRupert_image_add v _ h)
  have hF' : ¬ IsSimilarToAThreefoldSolid (tipAndTwoTriangles p q) := fun h => hF (threefold_translate v h)
  have T := S.remaining (fun h => hR' (locallyRupertIsRupert _ h)) hV hF' (fun h => (rupert_or_threefold_of_near hV h).elim hR' hF') (S.comparable hR')
  by_cases hn : Positive n
  · exact hR' (global_case O T hn)
  · exact hR' (local_case O T hn)

/-- The converse. Each case is about solids that are not in the family, so the uniqueness says that they are Rupert. -/
theorem RemainingSolid.isRupert (U : SeptopertFamilyIsUnique) (T : RemainingSolid p q n c) : IsRupert (tipAndTwoTriangles p q) := by
  by_contra h
  refine T.not_threefold (U _ ?_ ((isNopert_iff _).2 ⟨interior_nonempty ⟨T.independent, T.faces⟩, h⟩))
  rw [← TipPiercing.image_pts]
  exact card_image_le.trans (by simp)

theorem tenOpenCases_of_unique (U : SeptopertFamilyIsUnique) : TenOpenCases where
  equalLengths _ _ _ _ T _ _ _ _ _ := RemainingSolid.isRupert U T.toRemainingSolid
  unequalLengths _ _ _ _ T _ _ := RemainingSolid.isRupert U T.toRemainingSolid
  lowTip _ _ _ _ _ _ T _ _ := RemainingSolid.isRupert U T.toRemainingSolid
  negativeTip _ _ _ _ _ _ T _ _ _ := RemainingSolid.isRupert U T.toRemainingSolid
  commonDirection _ _ _ _ T _ _ _ := RemainingSolid.isRupert U T.toRemainingSolid
  oneLargeEntry _ _ _ _ T _ _ _ _ _ _ := RemainingSolid.isRupert U T.toRemainingSolid
  severalLargeEntries _ _ _ _ T _ _ _ _ _ _ _ _ _ _ _ _ _ _ := RemainingSolid.isRupert U T.toRemainingSolid
  largeCoordinate _ _ _ _ T _ _ _ _ _ _ := RemainingSolid.isRupert U T.toRemainingSolid
  oneWrongSign _ _ _ _ T _ _ _ _ _ _ _ _ _ _ _ _ _ := RemainingSolid.isRupert U T
  severalWrongSigns _ _ _ _ T _ _ _ _ _ _ _ _ _ _ _ := RemainingSolid.isRupert U T

end MinimalityExtra.CappedOctahedronCases

/-- **From the ten open cases**: A Nopert with at most seven vertices is similar to a member of the family of the Septopert. -/
theorem MinimalityExtra.septopertFamily_is_unique (O : MinimalityExtra.TenOpenCases) : ∀ V : Finset ℝ³, V.card ≤ 7 → IsNopert V → MinimalityExtra.IsSimilarToAThreefoldSolid V :=
  fun V h1 h2 => (MinimalityExtra.CappedOctahedronCases.rupert_or_threefold O V (MinimalityExtra.sevenVertexNopertIsACappedOctahedron V h1 h2)).resolve_left h2.2

theorem MinimalityExtra.septopertFamilyIsUniqueFromTenCases : MinimalityExtra.SeptopertFamilyIsUniqueFromTenCases :=
  ⟨MinimalityExtra.septopertFamily_is_unique, MinimalityExtra.CappedOctahedronCases.tenOpenCases_of_unique⟩

end

/-- info: 'MinimalityExtra.septopertFamily_is_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.septopertFamily_is_unique

/-- info: 'MinimalityExtra.septopertFamilyIsUniqueFromTenCases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.septopertFamilyIsUniqueFromTenCases
