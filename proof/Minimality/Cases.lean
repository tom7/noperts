module

public import MathlibSubset
public import Minimality.SpecialTypes
public import Minimality.Type21Ridge
public import Minimality.Type25
public import Minimality.Type26
public import Minimality.Type29Faces

/-!
# The non-simplicial 7-vertex types, case by case

One theorem per combinatorial type (face lists in `Minimality/SevenTypes.lean`): a nopert does not have seven points labelled `x 0, …, x 6`
realizing the type's faces, under the general-position hypotheses stated with each theorem.
The `_sv` versions settle the special value of Lemma T′ and ask the least. The other types are
closed elsewhere: 02, 07, 14 and 18 start from `not_two_quad_facets_vertex_obtuse_of_isFirstOrderNopert`, and
01, 03, 04, 06, 11 and 15 use `facet_card_le_four_of_isFirstOrderNopert` (both in `Minimality.lean`); 08, 09,
16, 20, 21, 24 and 29 rest on sign-matrix SAT cores, with hand proofs of what the cores leave out.
`Minimality.lean` combines them in `anySevenVertexNopertIsSimplicial`.
-/

@[expose] public section

/-- Seven labelled points of a first-order nopert: no three are collinear (else the middle
one is in the hull of the other six, which has an inward motion). -/
theorem noThreeCollinear_seven (x : Fin 7 → ℝ³) (h : Minimality.IsFirstOrderNopert (Finset.univ.image x))
    (hx : Function.Injective x) : Minimality.NoThreeCollinear (Finset.univ.image x) :=
  Minimality.noThreeCollinear_of_not_hasInwardMotion (by rw [Finset.card_image_of_injective _ hx]; simp)
    ((not_coplanar_iff_interior_convexHull_nonempty _).mp h.1) h.2

/-- **Type 25**: a first-order nopert does not have
seven points labelled so that `0246` (a quadrilateral), `013`, `136`, `056`,
`035`, `014` and `126` are facets (given by functionals negative off them);
general position here is `Minimality.EdgePar` along `13` (no other segment
parallel to it) and `Minimality.TriGenPar` at the lines of the planes of `013`
and `0246` and of `013` and `056`. At the edge view
a triangle face settles any tie of the far ends, and at a view whose hypothesis
is `Minimality.TriGenPar` (it has a triangle face) any tie of the far ends is
allowed, the triple tie with the shared vertex included (Lemma T at the tie; the
triangle face is one-sided). -/
theorem not_type25_of_isFirstOrderNopert (x : Fin 7 → ℝ³) (h : Minimality.IsFirstOrderNopert (Finset.univ.image x))
    (hx : Function.Injective x)
    (fA fD fF fG fH fE fI : ℝ³ →ᵃ[ℝ] ℝ)
    (hA : ∀ i, (i ∈ ({0, 2, 4, 6} : Finset (Fin 7)) → fA (x i) = 0) ∧
      (i ∉ ({0, 2, 4, 6} : Finset (Fin 7)) → fA (x i) < 0))
    (hD : ∀ i, (i ∈ ({0, 1, 3} : Finset (Fin 7)) → fD (x i) = 0) ∧
      (i ∉ ({0, 1, 3} : Finset (Fin 7)) → fD (x i) < 0))
    (hF : ∀ i, (i ∈ ({1, 3, 6} : Finset (Fin 7)) → fF (x i) = 0) ∧
      (i ∉ ({1, 3, 6} : Finset (Fin 7)) → fF (x i) < 0))
    (hG : ∀ i, (i ∈ ({0, 5, 6} : Finset (Fin 7)) → fG (x i) = 0) ∧
      (i ∉ ({0, 5, 6} : Finset (Fin 7)) → fG (x i) < 0))
    (hH : ∀ i, (i ∈ ({0, 3, 5} : Finset (Fin 7)) → fH (x i) = 0) ∧
      (i ∉ ({0, 3, 5} : Finset (Fin 7)) → fH (x i) < 0))
    (hE : ∀ i, (i ∈ ({0, 1, 4} : Finset (Fin 7)) → fE (x i) = 0) ∧
      (i ∉ ({0, 1, 4} : Finset (Fin 7)) → fE (x i) < 0))
    (hI : ∀ i, (i ∈ ({1, 2, 6} : Finset (Fin 7)) → fI (x i) = 0) ∧
      (i ∉ ({1, 2, 6} : Finset (Fin 7)) → fI (x i) < 0))
    (hZ1 : Minimality.EdgePar (Finset.univ.image x) (({0, 1, 3} : Finset (Fin 7)).image x) (({1, 3, 6} : Finset (Fin 7)).image x) (x 1) (x 3) ∨
      Minimality.EdgeFarP (Finset.univ.image x) (({0, 1, 3} : Finset (Fin 7)).image x)
      (({1, 3, 6} : Finset (Fin 7)).image x) (x 1) (x 3))
    (hT1 : Minimality.TriGenPar (Finset.univ.image x) (({0, 1, 3} : Finset (Fin 7)).image x)
      (({0, 2, 4, 6} : Finset (Fin 7)).image x) (x 0) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 1, 3} : Finset (Fin 7)).image x)
      (({0, 2, 4, 6} : Finset (Fin 7)).image x) (x 0))
    (hT2 : Minimality.TriGenPar (Finset.univ.image x) (({0, 1, 3} : Finset (Fin 7)).image x)
      (({0, 5, 6} : Finset (Fin 7)).image x) (x 0) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 1, 3} : Finset (Fin 7)).image x)
      (({0, 5, 6} : Finset (Fin 7)).image x) (x 0)) : False :=
  h.2 (Minimality.hasInwardMotion_type25 x hx (noThreeCollinear_seven x h hx)
    ((not_coplanar_iff_interior_convexHull_nonempty _).mp h.1)
    fA fD fF fG fH fE fI hA hD hF hG hH hE hI hZ1 hT1 hT2)

/-- **Type 26**: a first-order nopert does not have
seven points labelled so that `0246` (a quadrilateral), `034`, `235`, `136`,
`013`, `016`, `245` and `345` are facets (given by functionals negative off
them); general position here is `Minimality.EdgePar` along `04` (no other
segment parallel to it) and `Minimality.TriGenPar` at the lines of the planes of
`0246` and `235` and of `0246` and `136`. At the edge view
a triangle face settles any tie of the far ends, and at a view whose hypothesis
is `Minimality.TriGenPar` (it has a triangle face) any tie of the far ends is
allowed, the triple tie with the shared vertex included (Lemma T at the tie; the
triangle face is one-sided). -/
theorem not_type26_of_isFirstOrderNopert (x : Fin 7 → ℝ³) (h : Minimality.IsFirstOrderNopert (Finset.univ.image x))
    (hx : Function.Injective x)
    (fA fT fG fH fU fW fY fZ : ℝ³ →ᵃ[ℝ] ℝ)
    (hA : ∀ i, (i ∈ ({0, 2, 4, 6} : Finset (Fin 7)) → fA (x i) = 0) ∧
      (i ∉ ({0, 2, 4, 6} : Finset (Fin 7)) → fA (x i) < 0))
    (hT : ∀ i, (i ∈ ({0, 3, 4} : Finset (Fin 7)) → fT (x i) = 0) ∧
      (i ∉ ({0, 3, 4} : Finset (Fin 7)) → fT (x i) < 0))
    (hG : ∀ i, (i ∈ ({2, 3, 5} : Finset (Fin 7)) → fG (x i) = 0) ∧
      (i ∉ ({2, 3, 5} : Finset (Fin 7)) → fG (x i) < 0))
    (hH : ∀ i, (i ∈ ({1, 3, 6} : Finset (Fin 7)) → fH (x i) = 0) ∧
      (i ∉ ({1, 3, 6} : Finset (Fin 7)) → fH (x i) < 0))
    (hU : ∀ i, (i ∈ ({0, 1, 3} : Finset (Fin 7)) → fU (x i) = 0) ∧
      (i ∉ ({0, 1, 3} : Finset (Fin 7)) → fU (x i) < 0))
    (hW : ∀ i, (i ∈ ({0, 1, 6} : Finset (Fin 7)) → fW (x i) = 0) ∧
      (i ∉ ({0, 1, 6} : Finset (Fin 7)) → fW (x i) < 0))
    (hY : ∀ i, (i ∈ ({2, 4, 5} : Finset (Fin 7)) → fY (x i) = 0) ∧
      (i ∉ ({2, 4, 5} : Finset (Fin 7)) → fY (x i) < 0))
    (hZ : ∀ i, (i ∈ ({3, 4, 5} : Finset (Fin 7)) → fZ (x i) = 0) ∧
      (i ∉ ({3, 4, 5} : Finset (Fin 7)) → fZ (x i) < 0))
    (hZ1 : Minimality.EdgePar (Finset.univ.image x) (({0, 2, 4, 6} : Finset (Fin 7)).image x) (({0, 3, 4} : Finset (Fin 7)).image x) (x 0) (x 4) ∨
      Minimality.EdgeFarP (Finset.univ.image x) (({0, 2, 4, 6} : Finset (Fin 7)).image x)
      (({0, 3, 4} : Finset (Fin 7)).image x) (x 0) (x 4))
    (hT2 : Minimality.TriGenPar (Finset.univ.image x) (({0, 2, 4, 6} : Finset (Fin 7)).image x)
      (({2, 3, 5} : Finset (Fin 7)).image x) (x 2) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 2, 4, 6} : Finset (Fin 7)).image x)
      (({2, 3, 5} : Finset (Fin 7)).image x) (x 2))
    (hT6 : Minimality.TriGenPar (Finset.univ.image x) (({0, 2, 4, 6} : Finset (Fin 7)).image x)
      (({1, 3, 6} : Finset (Fin 7)).image x) (x 6) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 2, 4, 6} : Finset (Fin 7)).image x)
      (({1, 3, 6} : Finset (Fin 7)).image x) (x 6)) : False :=
  h.2 (Minimality.hasInwardMotion_type26 x hx (noThreeCollinear_seven x h hx)
    ((not_coplanar_iff_interior_convexHull_nonempty _).mp h.1)
    fA fT fG fH fU fW fY fZ hA hT hG hH hU hW hY hZ hZ1 hT2 hT6)

/-! ### The special value of Lemma T′ settled (types 05, 10, 12, 13, 17, 19, 22, 23, 27, 28)

Each of these types is decided by a number `s`. At `s = 1` three faces are edge-on in one view, and the
statements above ask a
condition there that excludes a single tie (`EdgeFar` along the forced parallel edge for
05, 10, 13, 17, 19, 23, 27; `TriGenFar` for 12, 22, 28), on top of their general position at
the views that coincide there. The statements below ask their general position only off
`s = 1`, and nothing at `s = 1`: every tie, and any segment parallel to the view, is settled
by a reading of Lemma T′ at one of the three corners or, at the triple tie of the three corners, by the
level triangle in the sector
tilts at the view (`Minimality/SpecialValue.lean`, `Minimality/SpecialTriple.lean`). Types 17, 19, 28 take one
more facet (`036`, `026`, `016`), which shows that the tied corners do not span a face. They
imply the statements above. -/

/-- **Type 05, the special value settled**: a first-order nopert does not have the faces of type 05, with
`Minimality.TriGenPar` (or `Minimality.TriGenFarP`) at the two views asked only where the
deciding number `fG x5 / fG x0 + fA x5 / fA x4` is not 1, and nothing asked where it is 1. -/
theorem not_type05_of_isFirstOrderNopert_sv (x : Fin 7 → ℝ³) (h : Minimality.IsFirstOrderNopert (Finset.univ.image x))
    (hx : Function.Injective x)
    (fA fB fG fK fH : ℝ³ →ᵃ[ℝ] ℝ)
    (hA : ∀ i, (i ∈ ({0, 1, 2, 3} : Finset (Fin 7)) → fA (x i) = 0) ∧
      (i ∉ ({0, 1, 2, 3} : Finset (Fin 7)) → fA (x i) < 0))
    (hB : ∀ i, (i ∈ ({0, 1, 4, 5} : Finset (Fin 7)) → fB (x i) = 0) ∧
      (i ∉ ({0, 1, 4, 5} : Finset (Fin 7)) → fB (x i) < 0))
    (hG : ∀ i, (i ∈ ({2, 4, 6} : Finset (Fin 7)) → fG (x i) = 0) ∧
      (i ∉ ({2, 4, 6} : Finset (Fin 7)) → fG (x i) < 0))
    (hK : ∀ i, (i ∈ ({4, 5, 6} : Finset (Fin 7)) → fK (x i) = 0) ∧
      (i ∉ ({4, 5, 6} : Finset (Fin 7)) → fK (x i) < 0))
    (hH : ∀ i, (i ∈ ({2, 3, 4} : Finset (Fin 7)) → fH (x i) = 0) ∧
      (i ∉ ({2, 3, 4} : Finset (Fin 7)) → fH (x i) < 0))
    (hT1 : fG (x 5) / fG (x 0) + fA (x 5) / fA (x 4) ≠ 1 →
      Minimality.TriGenPar (Finset.univ.image x) (({0, 1, 2, 3} : Finset (Fin 7)).image x)
        (({2, 4, 6} : Finset (Fin 7)).image x) (x 2) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 1, 2, 3} : Finset (Fin 7)).image x)
        (({2, 4, 6} : Finset (Fin 7)).image x) (x 2))
    (hT2 : fG (x 5) / fG (x 0) + fA (x 5) / fA (x 4) ≠ 1 →
      Minimality.TriGenPar (Finset.univ.image x) (({0, 1, 4, 5} : Finset (Fin 7)).image x)
        (({2, 4, 6} : Finset (Fin 7)).image x) (x 4) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 1, 4, 5} : Finset (Fin 7)).image x)
        (({2, 4, 6} : Finset (Fin 7)).image x) (x 4)) : False :=
  h.2 (Minimality.hasInwardMotion_type05_sv x hx (noThreeCollinear_seven x h hx)
    fA fB fG fK fH hA hB hG hK hH hT1 hT2)

/-- **Type 10, the special value settled**: a first-order nopert does not have the faces of type 10. General position is
asked only where `fB x0 / fB x2 + fA x0 / fA x3` is not 1, and nothing asked where it is 1. -/
theorem not_type10_of_isFirstOrderNopert_sv (x : Fin 7 → ℝ³) (h : Minimality.IsFirstOrderNopert (Finset.univ.image x))
    (hx : Function.Injective x)
    (fA fB fC fD : ℝ³ →ᵃ[ℝ] ℝ)
    (hA : ∀ i, (i ∈ ({1, 2, 4, 5} : Finset (Fin 7)) → fA (x i) = 0) ∧
      (i ∉ ({1, 2, 4, 5} : Finset (Fin 7)) → fA (x i) < 0))
    (hB : ∀ i, (i ∈ ({1, 3, 4, 6} : Finset (Fin 7)) → fB (x i) = 0) ∧
      (i ∉ ({1, 3, 4, 6} : Finset (Fin 7)) → fB (x i) < 0))
    (hC : ∀ i, (i ∈ ({2, 3, 5, 6} : Finset (Fin 7)) → fC (x i) = 0) ∧
      (i ∉ ({2, 3, 5, 6} : Finset (Fin 7)) → fC (x i) < 0))
    (hD : ∀ i, (i ∈ ({0, 2, 3} : Finset (Fin 7)) → fD (x i) = 0) ∧
      (i ∉ ({0, 2, 3} : Finset (Fin 7)) → fD (x i) < 0))
    (hZ1 : fB (x 0) / fB (x 2) + fA (x 0) / fA (x 3) ≠ 1 →
      Minimality.EdgeTieR (Finset.univ.image x) (({1, 2, 4, 5} : Finset (Fin 7)).image x)
        (({1, 3, 4, 6} : Finset (Fin 7)).image x) (x 1) (x 4) ∨
      Minimality.EdgeFarP (Finset.univ.image x) (({1, 2, 4, 5} : Finset (Fin 7)).image x)
        (({1, 3, 4, 6} : Finset (Fin 7)).image x) (x 1) (x 4))
    (hT2 : fB (x 0) / fB (x 2) + fA (x 0) / fA (x 3) ≠ 1 →
      Minimality.TriGenPar (Finset.univ.image x) (({0, 2, 3} : Finset (Fin 7)).image x)
        (({1, 2, 4, 5} : Finset (Fin 7)).image x) (x 2) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 2, 3} : Finset (Fin 7)).image x)
        (({1, 2, 4, 5} : Finset (Fin 7)).image x) (x 2)) : False :=
  h.2 (Minimality.hasInwardMotion_type10_sv x hx (noThreeCollinear_seven x h hx)
    ((not_coplanar_iff_interior_convexHull_nonempty _).mp h.1)
    fA fB fC fD hA hB hC hD hZ1 hT2)

/-- **Type 13, the special value settled**: a first-order nopert does not have the faces of type 13. General position is
asked only where `fB x3 / fB x1 + fA x3 / fA x2` is not 1, and nothing asked where it is 1. -/
theorem not_type13_of_isFirstOrderNopert_sv (x : Fin 7 → ℝ³) (h : Minimality.IsFirstOrderNopert (Finset.univ.image x))
    (hx : Function.Injective x)
    (fA fB fD fG : ℝ³ →ᵃ[ℝ] ℝ)
    (hA : ∀ i, (i ∈ ({0, 1, 4, 5} : Finset (Fin 7)) → fA (x i) = 0) ∧
      (i ∉ ({0, 1, 4, 5} : Finset (Fin 7)) → fA (x i) < 0))
    (hB : ∀ i, (i ∈ ({2, 4, 5, 6} : Finset (Fin 7)) → fB (x i) = 0) ∧
      (i ∉ ({2, 4, 5, 6} : Finset (Fin 7)) → fB (x i) < 0))
    (hD : ∀ i, (i ∈ ({1, 2, 3} : Finset (Fin 7)) → fD (x i) = 0) ∧
      (i ∉ ({1, 2, 3} : Finset (Fin 7)) → fD (x i) < 0))
    (hG : ∀ i, (i ∈ ({1, 2, 6} : Finset (Fin 7)) → fG (x i) = 0) ∧
      (i ∉ ({1, 2, 6} : Finset (Fin 7)) → fG (x i) < 0))
    (hZ1 : fB (x 3) / fB (x 1) + fA (x 3) / fA (x 2) ≠ 1 →
      Minimality.EdgeTieR (Finset.univ.image x) (({0, 1, 4, 5} : Finset (Fin 7)).image x)
        (({2, 4, 5, 6} : Finset (Fin 7)).image x) (x 4) (x 5) ∨
      Minimality.EdgeFarP (Finset.univ.image x) (({0, 1, 4, 5} : Finset (Fin 7)).image x)
        (({2, 4, 5, 6} : Finset (Fin 7)).image x) (x 4) (x 5))
    (hT2 : fB (x 3) / fB (x 1) + fA (x 3) / fA (x 2) ≠ 1 →
      Minimality.TriGenPar (Finset.univ.image x) (({0, 1, 4, 5} : Finset (Fin 7)).image x)
        (({1, 2, 3} : Finset (Fin 7)).image x) (x 1) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 1, 4, 5} : Finset (Fin 7)).image x)
        (({1, 2, 3} : Finset (Fin 7)).image x) (x 1)) : False :=
  h.2 (Minimality.hasInwardMotion_type13_sv x hx (noThreeCollinear_seven x h hx)
    ((not_coplanar_iff_interior_convexHull_nonempty _).mp h.1)
    fA fB fD fG hA hB hD hG hZ1 hT2)

/-- **Type 17, the special value settled**: a first-order nopert does not have the faces of type 17. General position is
asked only where `fB x0 / fB x6 + fD x0 / fD x4` is not 1, and nothing asked where it is 1;
`036` is one more facet. -/
theorem not_type17_of_isFirstOrderNopert_sv (x : Fin 7 → ℝ³) (h : Minimality.IsFirstOrderNopert (Finset.univ.image x))
    (hx : Function.Injective x)
    (fA fB fD fE fF : ℝ³ →ᵃ[ℝ] ℝ)
    (hA : ∀ i, (i ∈ ({0, 2, 4, 6} : Finset (Fin 7)) → fA (x i) = 0) ∧
      (i ∉ ({0, 2, 4, 6} : Finset (Fin 7)) → fA (x i) < 0))
    (hB : ∀ i, (i ∈ ({2, 3, 4, 5} : Finset (Fin 7)) → fB (x i) = 0) ∧
      (i ∉ ({2, 3, 4, 5} : Finset (Fin 7)) → fB (x i) < 0))
    (hD : ∀ i, (i ∈ ({1, 3, 6} : Finset (Fin 7)) → fD (x i) = 0) ∧
      (i ∉ ({1, 3, 6} : Finset (Fin 7)) → fD (x i) < 0))
    (hE : ∀ i, (i ∈ ({0, 3, 4} : Finset (Fin 7)) → fE (x i) = 0) ∧
      (i ∉ ({0, 3, 4} : Finset (Fin 7)) → fE (x i) < 0))
    (hF : ∀ i, (i ∈ ({0, 3, 6} : Finset (Fin 7)) → fF (x i) = 0) ∧
      (i ∉ ({0, 3, 6} : Finset (Fin 7)) → fF (x i) < 0))
    (hT1 : fB (x 0) / fB (x 6) + fD (x 0) / fD (x 4) ≠ 1 →
      Minimality.TriGenPar (Finset.univ.image x) (({1, 3, 6} : Finset (Fin 7)).image x)
        (({2, 3, 4, 5} : Finset (Fin 7)).image x) (x 3) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({1, 3, 6} : Finset (Fin 7)).image x)
        (({2, 3, 4, 5} : Finset (Fin 7)).image x) (x 3))
    (hT2 : fB (x 0) / fB (x 6) + fD (x 0) / fD (x 4) ≠ 1 →
      Minimality.TriGenPar (Finset.univ.image x) (({0, 2, 4, 6} : Finset (Fin 7)).image x)
        (({1, 3, 6} : Finset (Fin 7)).image x) (x 6) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 2, 4, 6} : Finset (Fin 7)).image x)
        (({1, 3, 6} : Finset (Fin 7)).image x) (x 6)) : False :=
  h.2 (Minimality.hasInwardMotion_type17_sv x hx (noThreeCollinear_seven x h hx)
    fA fB fD fE fF hA hB hD hE hF hT1 hT2)

/-- **Type 19, the special value settled**: a first-order nopert does not have the faces of type 19. General position is
asked only where `fB x4 / fB x0 + fA x4 / fA x6` is not 1, and nothing asked where it is 1;
`026` is one more facet. -/
theorem not_type19_of_isFirstOrderNopert_sv (x : Fin 7 → ℝ³) (h : Minimality.IsFirstOrderNopert (Finset.univ.image x))
    (hx : Function.Injective x)
    (fA fB fD fG fE : ℝ³ →ᵃ[ℝ] ℝ)
    (hA : ∀ i, (i ∈ ({0, 2, 3, 5} : Finset (Fin 7)) → fA (x i) = 0) ∧
      (i ∉ ({0, 2, 3, 5} : Finset (Fin 7)) → fA (x i) < 0))
    (hB : ∀ i, (i ∈ ({1, 3, 5, 6} : Finset (Fin 7)) → fB (x i) = 0) ∧
      (i ∉ ({1, 3, 5, 6} : Finset (Fin 7)) → fB (x i) < 0))
    (hD : ∀ i, (i ∈ ({0, 4, 6} : Finset (Fin 7)) → fD (x i) = 0) ∧
      (i ∉ ({0, 4, 6} : Finset (Fin 7)) → fD (x i) < 0))
    (hG : ∀ i, (i ∈ ({3, 4, 6} : Finset (Fin 7)) → fG (x i) = 0) ∧
      (i ∉ ({3, 4, 6} : Finset (Fin 7)) → fG (x i) < 0))
    (hE : ∀ i, (i ∈ ({0, 2, 6} : Finset (Fin 7)) → fE (x i) = 0) ∧
      (i ∉ ({0, 2, 6} : Finset (Fin 7)) → fE (x i) < 0))
    (hZ1 : fB (x 4) / fB (x 0) + fA (x 4) / fA (x 6) ≠ 1 →
      Minimality.EdgeTieR (Finset.univ.image x) (({0, 2, 3, 5} : Finset (Fin 7)).image x)
        (({1, 3, 5, 6} : Finset (Fin 7)).image x) (x 3) (x 5) ∨
      Minimality.EdgeFarP (Finset.univ.image x) (({0, 2, 3, 5} : Finset (Fin 7)).image x)
        (({1, 3, 5, 6} : Finset (Fin 7)).image x) (x 3) (x 5))
    (hT2 : fB (x 4) / fB (x 0) + fA (x 4) / fA (x 6) ≠ 1 →
      Minimality.TriGenPar (Finset.univ.image x) (({0, 2, 3, 5} : Finset (Fin 7)).image x)
        (({0, 4, 6} : Finset (Fin 7)).image x) (x 0) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 2, 3, 5} : Finset (Fin 7)).image x)
        (({0, 4, 6} : Finset (Fin 7)).image x) (x 0)) : False :=
  h.2 (Minimality.hasInwardMotion_type19_sv x hx (noThreeCollinear_seven x h hx)
    ((not_coplanar_iff_interior_convexHull_nonempty _).mp h.1)
    fA fB fD fG fE hA hB hD hG hE hZ1 hT2)

/-- **Type 23, the special value settled**: a first-order nopert does not have the faces of type 23. General position is
asked only where `fA x6 / fA x1 + fD x6 / fD x5` is not 1, and nothing asked where it is 1. -/
theorem not_type23_of_isFirstOrderNopert_sv (x : Fin 7 → ℝ³) (h : Minimality.IsFirstOrderNopert (Finset.univ.image x))
    (hx : Function.Injective x)
    (fA fD fE fH fK : ℝ³ →ᵃ[ℝ] ℝ)
    (hA : ∀ i, (i ∈ ({0, 3, 4, 5} : Finset (Fin 7)) → fA (x i) = 0) ∧
      (i ∉ ({0, 3, 4, 5} : Finset (Fin 7)) → fA (x i) < 0))
    (hD : ∀ i, (i ∈ ({0, 1, 4} : Finset (Fin 7)) → fD (x i) = 0) ∧
      (i ∉ ({0, 1, 4} : Finset (Fin 7)) → fD (x i) < 0))
    (hE : ∀ i, (i ∈ ({1, 2, 5} : Finset (Fin 7)) → fE (x i) = 0) ∧
      (i ∉ ({1, 2, 5} : Finset (Fin 7)) → fE (x i) < 0))
    (hH : ∀ i, (i ∈ ({1, 5, 6} : Finset (Fin 7)) → fH (x i) = 0) ∧
      (i ∉ ({1, 5, 6} : Finset (Fin 7)) → fH (x i) < 0))
    (hK : ∀ i, (i ∈ ({4, 5, 6} : Finset (Fin 7)) → fK (x i) = 0) ∧
      (i ∉ ({4, 5, 6} : Finset (Fin 7)) → fK (x i) < 0))
    (hZ1 : fA (x 6) / fA (x 1) + fD (x 6) / fD (x 5) ≠ 1 →
      Minimality.EdgePar (Finset.univ.image x) (({0, 1, 4} : Finset (Fin 7)).image x) (({0, 3, 4, 5} : Finset (Fin 7)).image x) (x 0) (x 4) ∨
      Minimality.EdgeFarP (Finset.univ.image x) (({0, 1, 4} : Finset (Fin 7)).image x)
        (({0, 3, 4, 5} : Finset (Fin 7)).image x) (x 0) (x 4))
    (hT1 : fA (x 6) / fA (x 1) + fD (x 6) / fD (x 5) ≠ 1 →
      Minimality.TriGenPar (Finset.univ.image x) (({0, 1, 4} : Finset (Fin 7)).image x)
        (({1, 5, 6} : Finset (Fin 7)).image x) (x 1) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 1, 4} : Finset (Fin 7)).image x)
        (({1, 5, 6} : Finset (Fin 7)).image x) (x 1))
    (hT2 : fA (x 6) / fA (x 1) + fD (x 6) / fD (x 5) ≠ 1 →
      Minimality.TriGenPar (Finset.univ.image x) (({0, 3, 4, 5} : Finset (Fin 7)).image x)
        (({1, 2, 5} : Finset (Fin 7)).image x) (x 5) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 3, 4, 5} : Finset (Fin 7)).image x)
        (({1, 2, 5} : Finset (Fin 7)).image x) (x 5)) : False :=
  h.2 (Minimality.hasInwardMotion_type23_sv x hx (noThreeCollinear_seven x h hx)
    ((not_coplanar_iff_interior_convexHull_nonempty _).mp h.1)
    fA fD fE fH fK hA hD hE hH hK hZ1 hT1 hT2)

/-- **Type 27, the special value settled**: a first-order nopert does not have the faces of type 27. General position is
asked only where `fG x2 / fG x5` is not 1, and nothing asked where it is 1. -/
theorem not_type27_of_isFirstOrderNopert_sv (x : Fin 7 → ℝ³) (h : Minimality.IsFirstOrderNopert (Finset.univ.image x))
    (hx : Function.Injective x)
    (fB fD fE fG fH fI fJ : ℝ³ →ᵃ[ℝ] ℝ)
    (hB : ∀ i, (i ∈ ({2, 3, 5, 6} : Finset (Fin 7)) → fB (x i) = 0) ∧
      (i ∉ ({2, 3, 5, 6} : Finset (Fin 7)) → fB (x i) < 0))
    (hD : ∀ i, (i ∈ ({0, 2, 5} : Finset (Fin 7)) → fD (x i) = 0) ∧
      (i ∉ ({0, 2, 5} : Finset (Fin 7)) → fD (x i) < 0))
    (hE : ∀ i, (i ∈ ({0, 1, 6} : Finset (Fin 7)) → fE (x i) = 0) ∧
      (i ∉ ({0, 1, 6} : Finset (Fin 7)) → fE (x i) < 0))
    (hG : ∀ i, (i ∈ ({0, 4, 6} : Finset (Fin 7)) → fG (x i) = 0) ∧
      (i ∉ ({0, 4, 6} : Finset (Fin 7)) → fG (x i) < 0))
    (hH : ∀ i, (i ∈ ({0, 4, 5} : Finset (Fin 7)) → fH (x i) = 0) ∧
      (i ∉ ({0, 4, 5} : Finset (Fin 7)) → fH (x i) < 0))
    (hI : ∀ i, (i ∈ ({0, 1, 2} : Finset (Fin 7)) → fI (x i) = 0) ∧
      (i ∉ ({0, 1, 2} : Finset (Fin 7)) → fI (x i) < 0))
    (hJ : ∀ i, (i ∈ ({4, 5, 6} : Finset (Fin 7)) → fJ (x i) = 0) ∧
      (i ∉ ({4, 5, 6} : Finset (Fin 7)) → fJ (x i) < 0))
    (hZ1 : fG (x 2) / fG (x 5) ≠ 1 →
      Minimality.EdgePar (Finset.univ.image x) (({0, 2, 5} : Finset (Fin 7)).image x) (({2, 3, 5, 6} : Finset (Fin 7)).image x) (x 2) (x 5) ∨
      Minimality.EdgeFarP (Finset.univ.image x) (({0, 2, 5} : Finset (Fin 7)).image x)
        (({2, 3, 5, 6} : Finset (Fin 7)).image x) (x 2) (x 5))
    (hT1 : fG (x 2) / fG (x 5) ≠ 1 →
      Minimality.TriGenPar (Finset.univ.image x) (({0, 1, 6} : Finset (Fin 7)).image x)
        (({2, 3, 5, 6} : Finset (Fin 7)).image x) (x 6) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 1, 6} : Finset (Fin 7)).image x)
        (({2, 3, 5, 6} : Finset (Fin 7)).image x) (x 6))
    (hT2 : fG (x 2) / fG (x 5) ≠ 1 →
      Minimality.TriGenPar (Finset.univ.image x) (({0, 2, 5} : Finset (Fin 7)).image x)
        (({0, 4, 6} : Finset (Fin 7)).image x) (x 0) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 2, 5} : Finset (Fin 7)).image x)
        (({0, 4, 6} : Finset (Fin 7)).image x) (x 0)) : False :=
  h.2 (Minimality.hasInwardMotion_type27_sv x hx (noThreeCollinear_seven x h hx)
    ((not_coplanar_iff_interior_convexHull_nonempty _).mp h.1)
    fB fD fE fG fH fI fJ hB hD hE hG hH hI hJ hZ1 hT1 hT2)

/-- **Type 12, the special value settled**: a first-order nopert does not have the faces of type 12. General position is
asked only where `fD x6 / fD x3 + fA x6 / fA x2` is not 1, and nothing asked where it is 1. -/
theorem not_type12_of_isFirstOrderNopert_sv (x : Fin 7 → ℝ³) (h : Minimality.IsFirstOrderNopert (Finset.univ.image x))
    (hx : Function.Injective x)
    (fA fB fD fG fJ : ℝ³ →ᵃ[ℝ] ℝ)
    (hA : ∀ i, (i ∈ ({0, 1, 3, 5} : Finset (Fin 7)) → fA (x i) = 0) ∧
      (i ∉ ({0, 1, 3, 5} : Finset (Fin 7)) → fA (x i) < 0))
    (hB : ∀ i, (i ∈ ({0, 3, 4, 6} : Finset (Fin 7)) → fB (x i) = 0) ∧
      (i ∉ ({0, 3, 4, 6} : Finset (Fin 7)) → fB (x i) < 0))
    (hD : ∀ i, (i ∈ ({0, 2, 4} : Finset (Fin 7)) → fD (x i) = 0) ∧
      (i ∉ ({0, 2, 4} : Finset (Fin 7)) → fD (x i) < 0))
    (hG : ∀ i, (i ∈ ({2, 3, 6} : Finset (Fin 7)) → fG (x i) = 0) ∧
      (i ∉ ({2, 3, 6} : Finset (Fin 7)) → fG (x i) < 0))
    (hJ : ∀ i, (i ∈ ({2, 4, 6} : Finset (Fin 7)) → fJ (x i) = 0) ∧
      (i ∉ ({2, 4, 6} : Finset (Fin 7)) → fJ (x i) < 0))
    (hT1 : fD (x 6) / fD (x 3) + fA (x 6) / fA (x 2) ≠ 1 →
      Minimality.TriGenPar (Finset.univ.image x) (({0, 1, 3, 5} : Finset (Fin 7)).image x)
        (({0, 2, 4} : Finset (Fin 7)).image x) (x 0) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 1, 3, 5} : Finset (Fin 7)).image x)
        (({0, 2, 4} : Finset (Fin 7)).image x) (x 0))
    (hT2 : fD (x 6) / fD (x 3) + fA (x 6) / fA (x 2) ≠ 1 →
      Minimality.TriGenPar (Finset.univ.image x) (({0, 2, 4} : Finset (Fin 7)).image x)
        (({2, 3, 6} : Finset (Fin 7)).image x) (x 2) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 2, 4} : Finset (Fin 7)).image x)
        (({2, 3, 6} : Finset (Fin 7)).image x) (x 2)) : False :=
  h.2 (Minimality.hasInwardMotion_type12_sv x hx (noThreeCollinear_seven x h hx)
    fA fB fD fG fJ hA hB hD hG hJ hT1 hT2)

/-- **Type 22, the special value settled**: a first-order nopert does not have the faces of type 22. General position is
asked only where `fG x5 / fG x1 + fA x5 / fA x2` is not 1, and nothing asked where it is 1. -/
theorem not_type22_of_isFirstOrderNopert_sv (x : Fin 7 → ℝ³) (h : Minimality.IsFirstOrderNopert (Finset.univ.image x))
    (hx : Function.Injective x)
    (fA fD fG fN fI : ℝ³ →ᵃ[ℝ] ℝ)
    (hA : ∀ i, (i ∈ ({0, 1, 3, 4} : Finset (Fin 7)) → fA (x i) = 0) ∧
      (i ∉ ({0, 1, 3, 4} : Finset (Fin 7)) → fA (x i) < 0))
    (hD : ∀ i, (i ∈ ({1, 2, 5} : Finset (Fin 7)) → fD (x i) = 0) ∧
      (i ∉ ({1, 2, 5} : Finset (Fin 7)) → fD (x i) < 0))
    (hG : ∀ i, (i ∈ ({2, 4, 6} : Finset (Fin 7)) → fG (x i) = 0) ∧
      (i ∉ ({2, 4, 6} : Finset (Fin 7)) → fG (x i) < 0))
    (hN : ∀ i, (i ∈ ({1, 4, 6} : Finset (Fin 7)) → fN (x i) = 0) ∧
      (i ∉ ({1, 4, 6} : Finset (Fin 7)) → fN (x i) < 0))
    (hI : ∀ i, (i ∈ ({2, 5, 6} : Finset (Fin 7)) → fI (x i) = 0) ∧
      (i ∉ ({2, 5, 6} : Finset (Fin 7)) → fI (x i) < 0))
    (hT1 : fG (x 5) / fG (x 1) + fA (x 5) / fA (x 2) ≠ 1 →
      Minimality.TriGenPar (Finset.univ.image x) (({1, 2, 5} : Finset (Fin 7)).image x)
        (({2, 4, 6} : Finset (Fin 7)).image x) (x 2) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({1, 2, 5} : Finset (Fin 7)).image x)
        (({2, 4, 6} : Finset (Fin 7)).image x) (x 2))
    (hT2 : fG (x 5) / fG (x 1) + fA (x 5) / fA (x 2) ≠ 1 →
      Minimality.TriGenPar (Finset.univ.image x) (({0, 1, 3, 4} : Finset (Fin 7)).image x)
        (({2, 4, 6} : Finset (Fin 7)).image x) (x 4) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 1, 3, 4} : Finset (Fin 7)).image x)
        (({2, 4, 6} : Finset (Fin 7)).image x) (x 4)) : False :=
  h.2 (Minimality.hasInwardMotion_type22_sv x hx (noThreeCollinear_seven x h hx)
    fA fD fG fN fI hA hD hG hN hI hT1 hT2)

/-- **Type 28, the special value settled**: a first-order nopert does not have the faces of type 28. General position is
asked only where `fG x3 / fG x0 + fA x3 / fA x6` is not 1, and nothing asked where it is 1;
`016` is one more facet. -/
theorem not_type28_of_isFirstOrderNopert_sv (x : Fin 7 → ℝ³) (h : Minimality.IsFirstOrderNopert (Finset.univ.image x))
    (hx : Function.Injective x)
    (fA fD fG fH fF fM fE : ℝ³ →ᵃ[ℝ] ℝ)
    (hA : ∀ i, (i ∈ ({0, 2, 4, 5} : Finset (Fin 7)) → fA (x i) = 0) ∧
      (i ∉ ({0, 2, 4, 5} : Finset (Fin 7)) → fA (x i) < 0))
    (hD : ∀ i, (i ∈ ({0, 3, 6} : Finset (Fin 7)) → fD (x i) = 0) ∧
      (i ∉ ({0, 3, 6} : Finset (Fin 7)) → fD (x i) < 0))
    (hG : ∀ i, (i ∈ ({1, 4, 6} : Finset (Fin 7)) → fG (x i) = 0) ∧
      (i ∉ ({1, 4, 6} : Finset (Fin 7)) → fG (x i) < 0))
    (hH : ∀ i, (i ∈ ({0, 2, 3} : Finset (Fin 7)) → fH (x i) = 0) ∧
      (i ∉ ({0, 2, 3} : Finset (Fin 7)) → fH (x i) < 0))
    (hF : ∀ i, (i ∈ ({0, 1, 5} : Finset (Fin 7)) → fF (x i) = 0) ∧
      (i ∉ ({0, 1, 5} : Finset (Fin 7)) → fF (x i) < 0))
    (hM : ∀ i, (i ∈ ({1, 4, 5} : Finset (Fin 7)) → fM (x i) = 0) ∧
      (i ∉ ({1, 4, 5} : Finset (Fin 7)) → fM (x i) < 0))
    (hE : ∀ i, (i ∈ ({0, 1, 6} : Finset (Fin 7)) → fE (x i) = 0) ∧
      (i ∉ ({0, 1, 6} : Finset (Fin 7)) → fE (x i) < 0))
    (hT1 : fG (x 3) / fG (x 0) + fA (x 3) / fA (x 6) ≠ 1 →
      Minimality.TriGenPar (Finset.univ.image x) (({0, 2, 4, 5} : Finset (Fin 7)).image x)
        (({1, 4, 6} : Finset (Fin 7)).image x) (x 4) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 2, 4, 5} : Finset (Fin 7)).image x)
        (({1, 4, 6} : Finset (Fin 7)).image x) (x 4))
    (hT2 : fG (x 3) / fG (x 0) + fA (x 3) / fA (x 6) ≠ 1 →
      Minimality.TriGenPar (Finset.univ.image x) (({0, 2, 4, 5} : Finset (Fin 7)).image x)
        (({0, 3, 6} : Finset (Fin 7)).image x) (x 0) ∨
      Minimality.TriGenFarP (Finset.univ.image x) (({0, 2, 4, 5} : Finset (Fin 7)).image x)
        (({0, 3, 6} : Finset (Fin 7)).image x) (x 0)) : False :=
  h.2 (Minimality.hasInwardMotion_type28_sv x hx (noThreeCollinear_seven x h hx)
    fA fD fG fH fF fM fE hA hD hG hH hF hM hE hT1 hT2)

end
