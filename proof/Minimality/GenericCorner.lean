module

public import Minimality.CSLCorner
public import Minimality.LevelCorner

/-!
# GenericCorner: the facet-level Level Corner Slide Lemma over any `S0xFac`

`lcsl_facet` is `Type29.KSAT.K1Corner.lcsl29` with the corner vertex `v` a parameter and the facet family arbitrary
(the type-29 hypotheses `hte3` / `i.val < 3` are folded into one `hNj` over all vertices off the wall facet).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.CSLCorner

namespace Minimality.Gen

variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

/-- **Level Corner Slide Lemma at a trirectangular corner `v`, facet level.**  `J, M, K` the corner neighbours,
`tg` the triangular facet `v J M`, `te` the wall facet `{Wv, M, K, v}` missing `J`, `tf` a facet through `v, J, K`
missing `M`.  `P` (off `tf`) is level with `J` (`⟪N te, x P - x J⟫ = 0`), every other vertex off `te` is strictly short
of `J` along `v → J`, and `Wv` is beyond `M` along `v → M`: the polytope is Rupert. -/
theorem lcsl_facet (F : S0xFac m S x) (hx : Function.Injective x) (v J M K P Wv : Fin n) (tg te tf : Fin m)
    (hJv : J ≠ v) (hMv : M ≠ v) (hKv : K ≠ v)
    (hJM : ⟪x J - x v, x M - x v⟫ = 0) (hJK : ⟪x J - x v, x K - x v⟫ = 0)
    (hMK : ⟪x M - x v, x K - x v⟫ = 0)
    (hg : ∀ i, i ∈ S tg ↔ i = J ∨ i = M ∨ i = v) (hKg : K ∉ S tg)
    (hte : ∀ i, i ∈ S te ↔ i = Wv ∨ i = M ∨ i = K ∨ i = v) (hJte : J ∉ S te)
    (htf : J ∈ S tf ∧ K ∈ S tf ∧ v ∈ S tf ∧ M ∉ S tf)
    (hPtf : P ∉ S tf)
    (hlev : ⟪F.N te, x P - x J⟫ = 0)
    (hNj : ∀ i : Fin n, i ∉ S te → i ≠ J → i ≠ P → ⟪x i - x J, x J - x v⟫ < 0)
    (hWf : 0 < ⟪x Wv - x M, x M - x v⟫) :
    IsRupert (univ.image x) := by
  have hteM : M ∈ S te := (hte M).2 (Or.inr (Or.inl rfl))
  have hteK : K ∈ S te := (hte K).2 (Or.inr (Or.inr (Or.inl rfl)))
  have htev : v ∈ S te := (hte v).2 (Or.inr (Or.inr (Or.inr rfl)))
  have hteW : Wv ∈ S te := (hte Wv).2 (Or.inl rfl)
  obtain ⟨heN, hepar⟩ := edge_par F hx v J M K te hMv hKv hJK hJM hMK hteM hteK htev hJte
  have hMJ : ⟪x M - x v, x J - x v⟫ = 0 := by rw [real_inner_comm]; exact hJM
  obtain ⟨hfN, hfpar⟩ := edge_par F hx v M J K tf hJv hKv hMK hMJ hJK htf.1 htf.2.1 htf.2.2.1 htf.2.2.2
  have hee : 0 < ⟪x J - x v, x J - x v⟫ := real_inner_self_pos.2 (sub_ne_of_ne (hx) hJv)
  have hff : 0 < ⟪x M - x v, x M - x v⟫ := real_inner_self_pos.2 (sub_ne_of_ne (hx) hMv)
  have hgJ : J ∈ S tg := (hg J).2 (Or.inl rfl)
  have hgM : M ∈ S tg := (hg M).2 (Or.inr (Or.inl rfl))
  have hgv : v ∈ S tg := (hg v).2 (Or.inr (Or.inr rfl))
  refine IsLocallyRupert.isRupert <| Minimality.Split.LevelCorner.level_corner_euclid x v J M P Wv (x J - x v) (x M - x v) (-F.N tg)
    rfl rfl (sub_ne_of_ne (hx) hJv) (sub_ne_of_ne (hx) hMv) ?_ hJM ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro h
    have := fac_neg F hKg hgv
    rw [neg_eq_zero.1 h, inner_zero_left] at this
    exact lt_irrefl 0 this
  · rw [inner_neg_right, real_inner_comm, fac_zero F hgJ hgv, neg_zero]
  · rw [inner_neg_right, real_inner_comm, fac_zero F hgM hgv, neg_zero]
  · intro i h1 h2 h3
    have hi : i ∉ S tg := by
      rw [hg]; rintro (h | h | h)
      exacts [h2 h, h3 h, h1 h]
    rw [inner_neg_right, real_inner_comm]; linarith [fac_neg F hi hgv]
  · intro i
    refine ⟨(sign_tr (hepar _) heN hee).1 ?_, (sign_tr (hfpar _) hfN hff).1 ?_⟩
    · rw [real_inner_comm]; exact fac_le F i htev
    · rw [real_inner_comm]; exact fac_le F i htf.2.2.1
  · -- hPe: P level with J
    have h0 : ⟪x P - x J, x J - x v⟫ = 0 := (sign_tr (hepar _) heN hee).2.2 (by
      rw [real_inner_comm]; exact hlev)
    have : ⟪x P - x v, x J - x v⟫ = ⟪x P - x J, x J - x v⟫ + ⟪x J - x v, x J - x v⟫ := by
      rw [← inner_add_left]; congr 1; abel
    linarith
  · -- hPf: P off the floor wall
    exact (sign_tr (hfpar _) hfN hff).2.1 (by rw [real_inner_comm]; exact fac_neg F hPtf htf.2.2.1)
  · intro i hiJ hiP
    have key : ⟪x i - x v, x J - x v⟫ - ⟪x J - x v, x J - x v⟫ = ⟪x i - x J, x J - x v⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    by_cases hi : i ∈ S te
    · have : ⟪x i - x v, x J - x v⟫ = 0 := (sign_tr (hepar _) heN hee).2.2 (by
        rw [real_inner_comm]; exact fac_zero F hi htev)
      linarith
    · linarith [hNj i hi hiJ hiP]
  · exact (sign_tr (hepar _) heN hee).2.2 (by rw [real_inner_comm]; exact fac_zero F hteW htev)
  · have key : ⟪x Wv - x v, x M - x v⟫ - ⟪x M - x v, x M - x v⟫ = ⟪x Wv - x M, x M - x v⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    linarith
  · intro i hiW h0
    by_cases hi : i ∈ S te
    · rcases (hte i).1 hi with h | h | h | h
      · exact absurd h hiW
      · rw [h]
      · rw [h, real_inner_comm, hMK]; exact hff.le
      · rw [h, sub_self, inner_zero_left]; exact hff.le
    · have := (sign_tr (hepar _) heN hee).2.1 (by rw [real_inner_comm]; exact fac_neg F hi htev)
      linarith

end Minimality.Gen
