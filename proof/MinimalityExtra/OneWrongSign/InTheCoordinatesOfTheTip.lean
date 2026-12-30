module

public import MinimalityExtra.OneWrongSign.RowsOfTheSolid

/-!
# The theorem on one wrong sign in the coordinates of the tip

`oneWrongSignInCoordinates`: `OneWrongSignWithTwoNonpositiveProductsIsLocallyRupert` for `tipAndTwoTriangles p q` with the numbers `q`, `n`, `c` of `HasFacesAroundTheTip`. The numbers `H l` are the products of
`p l` with the normal of the top.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

open TipPiercing

/-- **One wrong sign.** All six coordinates are below `1`, `n k j ≤ 0` is the only product of the wrong sign, and the top is not higher at `p j` than at `p i`. The solid is locally Rupert if
`(A i - p k) (A j - p i) ≤ 0` and `(A j - p i) (A k - p j) ≤ 0`, where `A l = ∑ m, q l m • p m`. These two are only needed if `-n k j (|p k|² - p j p k) < |p j|² - p j p k`. -/
theorem oneWrongSignInCoordinates {p : Fin 3 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {c H : Fin 3 → ℝ} (hp : LinearIndependent ℝ p) (S : HasFacesAroundTheTip q n c)
    (hH : ∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1) (below : ∀ l m, l ≠ m → q l m < 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (wrong : n k j ≤ 0) (others : ∀ l m, l ≠ m → (l, m) ≠ (k, j) → 0 < n l m) (top : H j ≤ H i)
    (two : -n k j * (⟪p k, p k⟫ - ⟪p j, p k⟫) < ⟪p j, p j⟫ - ⟪p j, p k⟫ →
      ⟪∑ m, q i m • p m - p k, ∑ m, q j m • p m - p i⟫ ≤ 0 ∧ ⟪∑ m, q j m • p m - p i, ∑ m, q k m • p m - p j⟫ ≤ 0) :
    IsLocallyRupert (tipAndTwoTriangles p q) := by
  have hD : det3 (p 0) (p 1) (p 2) ≠ 0 := DistortedTriangle.det3_ne_zero_of_distinct hp (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := S
  obtain ⟨t, f, g, T, hb, -⟩ := TipPiercing.Shape.solid ⟨s1, s2, s3, s4, s5, s6, s7⟩ hD
  obtain ⟨h, hh, -, hv⟩ := exists_top hD hH
  have e : ∀ l, p l = ![pts p q 0, pts p q 1, pts p q 2] l - pts p q 6 := by intro l; fin_cases l <;> simp [pts]
  have e' : ∀ l, ![pts p q 3, pts p q 4, pts p q 5] l - pts p q 6 = ∑ m, q l m • p m := by intro l; fin_cases l <;> simp [pts]
  have P : ∀ l m, l ≠ m → (l, m) ≠ (k, j) → 0 < ⟪g l, p m⟫ := fun l m a b => by rw [hb]; exact others l m a b
  rw [← image_pts]
  refine oneWrongSignWithTwoNonpositiveProductsIsLocallyRupert (pts p q) q ?_ (fun l => by simp only [← e, e']) below i j k hij hjk hik g (fun l => ?_) h hh p e
    (P i j hij (by simp [hik])) (P i k hik (by simp [hik])) (P j i hij.symm (by simp [hjk])) (P j k hjk (by simp [hjk])) (P k i hik.symm (by simp [hij])) (by rw [hb]; exact wrong)
    (by rw [inner_sub_right, hv, hv]; linarith) (fun a => ?_)
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨_, T.t0⟩, ⟨_, T.t1⟩, ⟨_, T.t2⟩, ⟨_, T.f0⟩, ⟨_, T.f1⟩, ⟨_, T.f2⟩, ⟨_, T.g0⟩, ⟨_, T.g1⟩, ⟨_, T.g2⟩, ⟨h, hh⟩]
  · fin_cases l
    exacts [T.g0, T.g1, T.g2]
  · rw [hb, hb, s5, one_mul] at a
    rw [e', e', e']
    exact two a

/-- The hypotheses of `OneWrongSignWithTwoNonpositiveProductsIsLocallyRupert` can hold together. -/
theorem oneWrongSignWithTwoNonpositiveProductsIsLocallyRupert_example : IsLocallyRupert (Finset.univ.image OneWrongSign.example34) := by
  obtain ⟨h, hh⟩ := OneWrongSign.example34_faces {3, 4, 5} (by decide)
  have a := TipPiercing.inner_eq hh (i := 3) (j := 4) (by decide) (by decide)
  have b := TipPiercing.inner_eq hh (i := 3) (j := 5) (by decide) (by decide)
  have c := TipPiercing.less hh (i := 3) (j := 6) (by decide) (by decide)
  have hQP : ⟪h, (![OneWrongSign.example34 0, OneWrongSign.example34 1, OneWrongSign.example34 2] 1 - OneWrongSign.example34 6) -
      (![OneWrongSign.example34 0, OneWrongSign.example34 1, OneWrongSign.example34 2] 0 - OneWrongSign.example34 6)⟫ ≤ 0 := by
    simp [OneWrongSign.example34, PiLp.inner_apply, Fin.sum_univ_three] at a b c ⊢
    linarith
  refine oneWrongSignWithTwoNonpositiveProductsIsLocallyRupert _ OneWrongSign.example34q OneWrongSign.example34_faces OneWrongSign.example34_coordinates ?_ 0 1 2 (by decide) (by decide) (by decide)
    OneWrongSign.example34G OneWrongSign.example34_normals h hh _ (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ hQP (fun _ => ⟨?_, ?_⟩)
  · intro i l hil
    fin_cases i <;> fin_cases l <;> first | exact absurd rfl hil | (norm_num [OneWrongSign.example34q])
  iterate 6 (rw [← OneWrongSign.example34_products]; norm_num [OneWrongSign.example34n])
  all_goals
    simp [OneWrongSign.example34, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num

end MinimalityExtra
