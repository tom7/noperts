module

public import MinimalityExtra.OneWrongSign.RowsImplyPositiveProduct
public import MinimalityExtra.OneWrongSignCapSplit
public import MinimalityExtra.TipQuadrilateralRows
public import MinimalityExtra.CyclicTriangle

/-!
# One normal of the wrong sign, and two products that are not positive

The solid is an octahedron with the cap `x 6` over `x 0`, `x 1`, `x 2`, all six coordinates outside the diagonal are below `1`, and one of the six products of the edges at the tip with
the normals of the three faces next to `x 3`, `x 4`, `x 5` has the wrong sign: `⟪G k, p j⟫ ≤ 0`. The top is not higher at `x j` than at `x i`.

- `rows`: If such a solid is not locally Rupert, then it satisfies `LinkR.Rows`.
- `oneWrongSignWithTwoNonpositiveProductsIsLocallyRupert`: The theorem.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.WrongSign.OfTheSolid

open TipPiercing Below AcuteBase OneWrongSign

/-- **The rows of a solid that is not locally Rupert**, for normals with `⟪G l, p l⟫ = 1`. -/
theorem rows (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (below : ∀ i l, i ≠ l → q i l < 1)
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (G : Fin 3 → ℝ³) (hG : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l))
    (h : ℝ³) (hh : IsOuterNormal x {3, 4, 5} h) (p : Fin 3 → ℝ³) (hp : ∀ l, p l = ![x 0, x 1, x 2] l - x 6)
    (one : ∀ l, ⟪G l, p l⟫ = 1) (nij : 0 < ⟪G i, p j⟫) (nji : 0 < ⟪G j, p i⟫) (njk : 0 < ⟪G j, p k⟫) (nki : 0 < ⟪G k, p i⟫) (nkj : ⟪G k, p j⟫ ≤ 0)
    (hQP : ⟪h, p j - p i⟫ ≤ 0) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    LinkR.Rows (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) ⟪G j, p i⟫ ⟪G j, p k⟫ ⟪G k, p i⟫ (-⟪G k, p j⟫)
      ⟪p i, p i⟫ ⟪p j, p j⟫ ⟪p k, p k⟫ (-⟪p i, p j⟫) (-⟪p i, p k⟫) (-⟪p j, p k⟫) := by
  obtain ⟨t, f, H⟩ := solid_of faces hq hG (fun l => by rw [← hp]; exact one l)
  have N := H.nums
  have inn : ∀ l m, prod x G l m = ⟪G l, p m⟫ := fun l m => by rw [hp]; rfl
  have cap : ∀ a, ![x 3, x 4, x 5] a - x 6 = q a i • p i + q a j • p j + q a k • p k := fun a => cap_expand hq p hp a i j k hij hjk hik
  have rows : ∀ a l, ∑ m, q a m * prod x G l m = q a i * ⟪G l, p i⟫ + q a j * ⟪G l, p j⟫ + q a k * ⟪G l, p k⟫ := fun a l => by
    rw [sum_three' _ hij hjk hik]; simp only [inn]
  have R : ∀ a, ∑ m, q a m = q a i + q a j + q a k := fun a => sum_three' _ hij hjk hik
  have I0 := N.height i
  have J0 := N.height j
  have K0 := N.height k
  rw [R] at I0 J0 K0
  -- the signs of the products at the tip
  have perm := (H.perm hij hjk hik).no_acute (top_perm hh i j k hij hjk hik) (below_perm hij hjk hik below) (not_perm hij hjk hik hN)
  have s0 : ⟪p i, p j⟫ ≤ 0 := by rw [hp, hp]; exact perm.1
  have u0 : ⟪p i, p k⟫ ≤ 0 := by rw [hp, hp]; exact perm.2.1
  have w0 : ⟪p j, p k⟫ ≤ 0 := by rw [hp, hp]; exact perm.2.2
  have pne : ∀ l, p l ≠ 0 := fun l e => by have := one l; rw [e, inner_zero_right] at this; exact zero_ne_one this
  have L0 : ∀ l, 0 < ⟪p l, p l⟫ := fun l => real_inner_self_pos.2 (pne l)
  have A0 := L0 i
  have B0 := L0 j
  have C0 := L0 k
  have eij := real_inner_comm (p i) (p j)
  have eik := real_inner_comm (p i) (p k)
  have ejk := real_inner_comm (p j) (p k)
  -- the piercing numbers
  have sum := Below.sum_le H.toCap (not_opens hN)
  rw [sum_three' _ hij hjk hik, R, R, R] at sum
  have pier := fun a b c hab hbc hac => pierce_row faces hq below hN (fun l => ∑ m, q l m - 1) (fun l => q l l / (∑ m, q l m - 1)) (fun _ => rfl) (fun _ => rfl) p hp a b c hab hbc hac
    _ _ _ _ _ rfl rfl rfl rfl rfl
  have RP := pier i j k hij hjk hik
  have RQ := pier j i k hij.symm hik hjk
  have QP := pier i k j hik hjk.symm hij
  have PQ := pier j k i hjk hik.symm hij.symm
  simp only [R, eij, eik, ejk] at RP RQ QP PQ
  have cross : q i i * q j j < q i j * q j i := by
    have P1 := N.pierce i j hij
    have P2 := N.pierce j i hij.symm
    rw [R, R] at P1 P2
    have h1 := mul_lt_mul'' P1 P2 (mul_nonneg (N.pos i i).le J0.le) (mul_nonneg (N.pos j j).le I0.le)
    refine lt_of_mul_lt_mul_right (a := (q i i + q i j + q i k - 1) * (q j i + q j j + q j k - 1)) ?_ (mul_pos I0 J0).le
    linarith only [h1]
  -- the altitudes
  have alt := fun a b c hab hbc hac hg => altitude_any H hh hN below (p := p) (funext hp) (i := a) (j := b) (k := c) hab hbc hac rfl rfl hg
  have guard : ∀ a b c d : ℝ, 0 < a → 0 < b → c ≤ 0 → 0 < d → 0 < (b - c) * d + (a - c) := fun a b c d ha hb hc hd => by
    have := mul_pos (show 0 < b - c by linarith) hd
    linarith
  have yPQ := alt j i k hij.symm hik hjk (guard _ _ _ _ B0 A0 (eij.le.trans s0) nij)
  have xPQ := alt i j k hij hjk hik (guard _ _ _ _ A0 B0 s0 nji)
  have zQR := alt k j i hjk.symm hij.symm hik.symm (guard _ _ _ _ C0 B0 (by rw [ejk]; exact w0) njk)
  have xPR := alt i k j hik hjk.symm hij (guard _ _ _ _ A0 C0 u0 nki)
  have yQR := alt j k i hjk hik.symm hij.symm
  simp only [eij, eik, ejk] at yPQ xPQ zQR xPR yQR
  -- the angles
  have E : ∀ a b, p a - p b = ![x 0, x 1, x 2] a - ![x 0, x 1, x 2] b := fun a b => by rw [hp, hp, sub_sub_sub_cancel_right]
  have hGk : ⟪G k, p j - p i⟫ ≤ 0 := by rw [inner_sub_right]; linarith only [nkj, nki]
  have ang := BaseEdgeRows.two_angles x q faces hq below hN i j k hij hjk hik (p i) (p j) (p k) _ (hp i) (hp j) (hp k) rfl (G k) h (hG k) hh nki hGk hQP
  have ang2 := ang.2.1 (G j) (hG j)
  have ang1 := ang.1
  rw [one, one_mul] at ang2
  rw [eik, ejk] at ang1
  -- the faces
  have njX := N.face j i hij.symm
  have njZ := N.face j k hjk
  have nkX := N.face k i hik.symm
  have nkY := N.face k j hjk.symm
  rw [rows, one] at njX njZ nkX nkY
  have njk1 := N.below j k hjk
  have nki1 := N.below k i hik.symm
  rw [inn] at njk1 nki1
  -- the quadrilateral with the corners `x 6`, `x j`, `x (3 + i)`, `x k`
  have tip : (1 - q i k) * ⟪G j, p k⟫ ≤ q i i * ⟪G j, p i⟫ →
      0 ≤ q i i * (q i i * ⟪p i, p i⟫ + (1 - q i j) * -⟪p i, p j⟫ - q i k * -⟪p i, p k⟫) - (1 - q i k) * (-(q i i * -⟪p i, p k⟫) + (1 - q i j) * -⟪p j, p k⟫ + q i k * ⟪p k, p k⟫) := by
    intro ht
    have x0 := N.pos i i
    obtain ⟨α, hα⟩ : ∃ α, α = (1 - q i k) / q i i := ⟨_, rfl⟩
    have αx : α * q i i = 1 - q i k := by rw [hα, div_mul_cancel₀ _ x0.ne']
    have Q := quadrilateralRowsNextToTheTipOfSolidThatIsNotLocallyRupert x q (fun l m => ⟪G l, p m⟫) (nine_of_ten faces) hq one
      (fun l a hal => by have := N.face l a hal.symm; simpa only [inn] using this) hN i j k hij hjk hik nji nki 0 α (p i - (0 : ℝ) • p j - α • p k) le_rfl
      (by rw [hα]; exact div_nonneg (by linarith only [below i k hik]) x0.le)
      (by
        refine nonneg_of_mul_nonneg_left (b := q i i) ?_ x0
        have e : (⟪G j, p i⟫ - 0 - α * ⟪G j, p k⟫) * q i i = q i i * ⟪G j, p i⟫ - (1 - q i k) * ⟪G j, p k⟫ := by rw [← αx]; ring
        rw [e]; linarith only [ht])
      (by
        refine nonneg_of_mul_nonneg_left (b := q i i) ?_ x0
        have e : (⟪G k, p i⟫ - 0 * ⟪G k, p j⟫ - α) * q i i = q i j * -⟪G k, p j⟫ := by linear_combination nkX - αx
        rw [e]; exact mul_nonneg (N.pos i j).le (by linarith only [nkj]))
      (by rw [hp, hp, hp])
    have Q2 := Q.2
    rw [← hp, cap i] at Q2
    simp only [zero_smul, sub_zero, inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, eij, eik] at Q2
    have Q3 := mul_le_mul_of_nonneg_left Q2 x0.le
    rw [← αx]
    linarith only [Q3]
  exact {
    x0 := N.pos i i, b0 := N.pos i j, c0 := N.pos i k, d0 := N.pos j i, y0 := N.pos j j, f0 := N.pos j k, g0 := N.pos k i, z0 := N.pos k k
    c1 := below i k hik, d1 := below j i hij.symm, l1 := below k j hjk.symm
    I0 := I0, J0 := J0, K0 := K0, sum := sum, cross := cross
    njX := by linarith only [njX], njZ := by linarith only [njZ], nkX := by linarith only [nkX], nkY := by linarith only [nkY]
    σ0 := nji.le, ν0 := njk.le, ν1 := njk1, v0 := by linarith only [nkj], e1 := nki1
    A0 := A0, B0 := B0, C0 := C0, s0 := by linarith only [s0], u0 := by linarith only [u0], uw := by linarith only [ang1]
    RP := RP, RQ := RQ, QP := QP, PQ := PQ
    detPQ := by linarith only [xPQ.1], detPR := by linarith only [xPR.1], detQR := by linarith only [zQR.1]
    yPQ := by linarith only [yPQ.2], xPQ := by linarith only [xPQ.2], zQR := by linarith only [zQR.2], xPR := by linarith only [xPR.2]
    yQR := fun hv => by have := (yQR (by linarith only [hv])).2; linarith only [this]
    ang := by linarith only [ang2]
    tip := tip }

/-- **One normal of the wrong sign, for normals with `⟪G l, p l⟫ = 1`.** -/
theorem normalized (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ)
    (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (below : ∀ i l, i ≠ l → q i l < 1)
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (G : Fin 3 → ℝ³) (hG : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l))
    (h : ℝ³) (hh : IsOuterNormal x {3, 4, 5} h) (p : Fin 3 → ℝ³) (hp : ∀ l, p l = ![x 0, x 1, x 2] l - x 6)
    (one : ∀ l, ⟪G l, p l⟫ = 1) (nij : 0 < ⟪G i, p j⟫) (nik : 0 < ⟪G i, p k⟫) (nji : 0 < ⟪G j, p i⟫) (njk : 0 < ⟪G j, p k⟫) (nki : 0 < ⟪G k, p i⟫) (nkj : ⟪G k, p j⟫ ≤ 0)
    (hQP : ⟪h, p j - p i⟫ ≤ 0)
    (two : -⟪G k, p j⟫ * (⟪p k, p k⟫ - ⟪p j, p k⟫) < ⟪p j, p j⟫ - ⟪p j, p k⟫ →
      ⟪![x 3, x 4, x 5] i - x 6 - p k, ![x 3, x 4, x 5] j - x 6 - p i⟫ ≤ 0 ∧ ⟪![x 3, x 4, x 5] j - x 6 - p i, ![x 3, x 4, x 5] k - x 6 - p j⟫ ≤ 0) :
    IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have T := rows x q faces hq below i j k hij hjk hik G hG h hh p hp one nij nji njk nki nkj hQP hN
  have a0 := product_nonpos_of_oneWrongSignBelowTheCap x q faces hq below i j k hij hjk hik G hG h hh p hp nij nik nji njk nki nkj hQP hN
  have cap : ∀ a, ![x 3, x 4, x 5] a - x 6 = q a i • p i + q a j • p j + q a k • p k := fun a => cap_expand hq p hp a i j k hij hjk hik
  have eij := real_inner_comm (p i) (p j)
  have eik := real_inner_comm (p i) (p k)
  have ejk := real_inner_comm (p j) (p k)
  rw [cap i, cap k] at a0
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, eij, eik, ejk] at a0
  rcases le_or_gt (⟪p j, p j⟫ + -⟪p j, p k⟫) (-⟪G k, p j⟫ * (⟪p k, p k⟫ + -⟪p j, p k⟫)) with hg | hg
  · have := T.pos_of_guard_fails hg
    linarith only [this, a0]
  · obtain ⟨FG, GV⟩ := two (by linarith only [hg])
    rw [cap i, cap j] at FG
    rw [cap j, cap k] at GV
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, eij, eik, ejk] at FG GV
    have := T.pos_of_guard hg (by linarith only [FG]) (by linarith only [GV])
    linarith only [this, a0]

/-- `OneWrongSignWithTwoNonpositiveProductsIsLocallyRupert` is true. -/
theorem _root_.MinimalityExtra.oneWrongSignWithTwoNonpositiveProductsIsLocallyRupert : OneWrongSignWithTwoNonpositiveProductsIsLocallyRupert := by
  intro x q faces hq below i j k hij hjk hik G hG h hh p hp nij nik nji njk nki nkj hQP two
  have pos : ∀ l, 0 < ⟪G l, p l⟫ := by
    have h0 : IsOuterNormal x {0, 4, 5} (G 0) := hG 0
    have h1 : IsOuterNormal x {1, 3, 5} (G 1) := hG 1
    have h2 : IsOuterNormal x {2, 3, 4} (G 2) := hG 2
    have a : 0 < ⟪G 0, x 0 - x 6⟫ := by simpa using TipPiercing.less h0 (i := 0) (j := 6) (by decide) (by decide)
    have b : 0 < ⟪G 1, x 1 - x 6⟫ := by simpa using TipPiercing.less h1 (i := 1) (j := 6) (by decide) (by decide)
    have c : 0 < ⟪G 2, x 2 - x 6⟫ := by simpa using TipPiercing.less h2 (i := 2) (j := 6) (by decide) (by decide)
    intro l
    rw [hp]; fin_cases l
    exacts [a, b, c]
  have sc : ∀ l y, ⟪(⟪G l, p l⟫)⁻¹ • G l, y⟫ = (⟪G l, p l⟫)⁻¹ * ⟪G l, y⟫ := fun l y => real_inner_smul_left _ _ _
  have m : ∀ l y, 0 < ⟪G l, y⟫ → 0 < ⟪(⟪G l, p l⟫)⁻¹ • G l, y⟫ := fun l y hy => by rw [sc]; exact mul_pos (inv_pos.2 (pos l)) hy
  refine normalized x q faces hq below i j k hij hjk hik (fun l => (⟪G l, p l⟫)⁻¹ • G l)
    (fun l => TipPiercing.scale (hG l) (inv_pos.2 (pos l))) h hh p hp (fun l => ?_) (m _ _ nij) (m _ _ nik) (m _ _ nji) (m _ _ njk) (m _ _ nki) ?_ hQP (fun hg => two ?_)
  · rw [sc, inv_mul_cancel₀ (pos l).ne']
  · rw [sc]; exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 (pos k)).le nkj
  · rw [sc] at hg
    have h1 := mul_lt_mul_of_pos_left hg (pos k)
    have e : ⟪G k, p k⟫ * (-((⟪G k, p k⟫)⁻¹ * ⟪G k, p j⟫) * (⟪p k, p k⟫ - ⟪p j, p k⟫)) = -⟪G k, p j⟫ * (⟪p k, p k⟫ - ⟪p j, p k⟫) := by
      have := mul_inv_cancel₀ (pos k).ne'
      linear_combination (-⟪G k, p j⟫ * (⟪p k, p k⟫ - ⟪p j, p k⟫)) * this
    rwa [e] at h1

end MinimalityExtra.WrongSign.OfTheSolid
