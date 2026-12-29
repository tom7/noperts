module

public import MinimalityExtra.OverlapOfTwoCorners

/-!
# Two linear rows at an altitude, and a test with two directed corners

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces.

- `cuts_of_bounds`: if the altitude holds and one squared length lies between two multiples of the other, two linear rows hold.
- `lower_bound`, `upper_bound`: the two bounds from the views through two piercing points.
- `side_lower`, `side_upper`: the weaker bounds, which need no altitude.
- `twoCutsFromAnAltitudeForCoordinatesBelowOne`: the two rows.
- `twoDirectedCornersWithLinearRowsForCoordinatesBelowOne`: the test with two directed corners.

Why: in the letters `s = L + u`, `z = M + u`, `X = v + Γ * u`, `Y = w + Γ * u`, the altitude is `s * Y ≤ z * (Γ * s - X)`.
It is not linear, but the views through piercing points bound `z / s` from both sides.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.TwoCuts

open TipPiercing Below AcuteBase OneWrongSign OverlapOfTwoCorners

/-- **The two rows from two bounds** for the quotient `z / s`. -/
theorem cuts_of_bounds {Γ s z X Y A B : ℝ} (s0 : 0 < s) (z0 : 0 < z) (X0 : 0 ≤ X) (Y0 : 0 ≤ Y)
    (alt : s * Y ≤ z * (Γ * s - X)) (hA : A * s ≤ z) (hB : z ≤ B * s) : Y + A * X ≤ Γ * z ∧ Y ≤ B * (Γ * s - X) := by
  have d : 0 ≤ Γ * s - X := nonneg_of_mul_nonneg_right ((mul_nonneg s0.le Y0).trans alt) z0
  constructor
  · refine le_of_mul_le_mul_left ?_ s0
    linarith only [alt, mul_le_mul_of_nonneg_right hA X0]
  · refine le_of_mul_le_mul_left ?_ s0
    linarith only [alt, mul_le_mul_of_nonneg_right hB d]

example : (1 : ℝ) + 1 * 0 ≤ 1 * 1 ∧ (1 : ℝ) ≤ 1 * (1 * 1 - 0) :=
  cuts_of_bounds one_pos one_pos le_rfl zero_le_one (by norm_num) (by norm_num) (by norm_num)

/-- **The lower bound** from a view through two piercing points. -/
theorem lower_bound {p k Γ s z X Y A : ℝ} (s0 : 0 < s) (k0 : 0 ≤ k) (m0 : 0 < 1 - p - k) (XG : X ≤ Γ * s) (Y0 : 0 ≤ Y)
    (pierce : p * s ≤ (1 - p - k) * z + k * (X - Y)) (hA : A * (1 - p - k) ≤ p - k * Γ) : A * s ≤ z := by
  refine le_of_mul_le_mul_left ?_ m0
  linarith only [pierce, mul_le_mul_of_nonneg_right hA s0.le, mul_le_mul_of_nonneg_left XG k0, mul_nonneg k0 Y0]

example : (0 : ℝ) * 1 ≤ 1 :=
  lower_bound (p := 1 / 4) (k := 1 / 4) (Γ := 1) (X := 0) (Y := 0) one_pos (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num) (by norm_num)

/-- **The upper bound** from the other view. -/
theorem upper_bound {j k Γ s z X Y B : ℝ} (s0 : 0 < s) (z0 : 0 < z) (k0 : 0 ≤ k) (N0 : 0 < 1 - j - k) (X0 : 0 ≤ X) (B0 : 0 ≤ B)
    (alt : s * Y ≤ z * (Γ * s - X)) (pierce : j * z ≤ (1 - j - k) * s + k * (Y - X)) (hB : 1 - j - k ≤ B * (j - k * Γ)) :
    z ≤ B * s := by
  have d : 0 < j - k * Γ := pos_of_mul_pos_right (N0.trans_le hB) B0
  have h : (j - k * Γ) * z ≤ (1 - j - k) * s := by
    refine le_of_mul_le_mul_left ?_ s0
    linarith only [mul_le_mul_of_nonneg_left pierce s0.le, mul_le_mul_of_nonneg_left alt k0,
      mul_nonneg (mul_nonneg k0 X0) (add_nonneg z0.le s0.le)]
  refine le_of_mul_le_mul_left ?_ d
  linarith only [h, mul_le_mul_of_nonneg_right hB s0.le]

example : (1 : ℝ) ≤ 4 * 1 :=
  upper_bound (j := 1 / 4) (k := 0) (Γ := 1) (X := 0) (Y := 1) (B := 4) (s := 1) (z := 1) one_pos one_pos le_rfl (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The weak lower bound**, from the side of a piercing point. -/
theorem side_lower {p s z A : ℝ} (s0 : 0 < s) (p1 : p < 1) (side : p * (s + z) ≤ z) (hA : A * (1 - p) ≤ p) : A * s ≤ z := by
  refine le_of_mul_le_mul_left (a := 1 - p) ?_ (sub_pos.2 p1)
  linarith only [side, mul_le_mul_of_nonneg_right hA s0.le]

example : (1 : ℝ) * 1 ≤ 1 :=
  side_lower (p := 1 / 2) one_pos (by norm_num) (by norm_num) (by norm_num)

/-- **The weak upper bound.** -/
theorem side_upper {j s z B : ℝ} (s0 : 0 < s) (j0 : 0 < j) (side : j * (s + z) ≤ s) (hB : 1 - j ≤ B * j) : z ≤ B * s := by
  refine le_of_mul_le_mul_left ?_ j0
  linarith only [side, mul_le_mul_of_nonneg_right hB s0.le]

example : (1 : ℝ) ≤ 1 * 1 :=
  side_upper (j := 1 / 2) one_pos (by norm_num) (by norm_num) (by norm_num)

/-- **The two rows at an altitude.** -/
theorem _root_.MinimalityExtra.twoCutsFromAnAltitudeForCoordinatesBelowOne : TwoCutsFromAnAltitudeForCoordinatesBelowOne := by
  intro x q faces hq B hN i j k hij hjk hik p hp c hc F G hF hG Γ guard A E hA E0 hE
  have nine := nine_of_ten faces
  obtain ⟨t, f, g, H⟩ := exists_solid nine hq
  have N := H.nums
  -- the piercing numbers
  have cpos : ∀ l, 0 < c l := fun l => by rw [hc]; exact div_pos (N.pos l l) (N.height l)
  have S := MinimalityExtra.Below.sum_le H.toCap (not_opens hN)
  simp only [← hc] at S
  rw [RightAngledTipBounds.sum_three c hij hjk hik] at S
  have ci := cpos i
  have cj := cpos j
  have ck := cpos k
  -- the altitude
  have alt : ∃ L M u v w : ℝ, L = ⟪p i, p i⟫ ∧ M = ⟪p j, p j⟫ ∧ u = -⟪p i, p j⟫ ∧ v = -⟪p i, p k⟫ ∧ w = -⟪p j, p k⟫ ∧
      0 < L ∧ 0 < M ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 < L * M - u ^ 2 ∧ (M + u) * v + (L + u) * w ≤ Γ * (L * M - u ^ 2) := by
    refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have cji : ⟪p j, p i⟫ = ⟪p i, p j⟫ := real_inner_comm _ _
    rcases guard with ⟨s, le⟩ | ⟨s, le⟩
    · have a := row_altitude x q faces hq B hN i j k hij hjk hik p hp G hG (hp i ▸ s) _ _ _ _ _ rfl rfl rfl rfl rfl
      obtain ⟨a, D, L0, M0, u0, v0, w0⟩ := a
      refine ⟨L0, M0, u0, v0, w0, D, le_of_mul_le_mul_left ?_ (N.pos i k)⟩
      linarith only [a, mul_le_mul_of_nonneg_right le D.le]
    · have a := row_altitude x q faces hq B hN j i k hij.symm hik hjk p hp F hF (hp j ▸ s) _ _ _ _ _ rfl rfl rfl rfl rfl
      simp only [cji] at a
      obtain ⟨a, D, M0, L0, u0, w0, v0⟩ := a
      have D' : 0 < ⟪p i, p i⟫ * ⟪p j, p j⟫ - (-⟪p i, p j⟫) ^ 2 := by rwa [mul_comm]
      refine ⟨L0, M0, u0, v0, w0, D', le_of_mul_le_mul_left ?_ (N.pos j k)⟩
      linarith only [a, mul_le_mul_of_nonneg_right le D.le]
  obtain ⟨L, M, u, v, w, eL, eM, eu, ev, ew, L0, M0, u0, v0, w0, D, alt⟩ := alt
  have Γ0 : 0 ≤ Γ := by
    refine nonneg_of_mul_nonneg_left (b := L * M - u ^ 2) (le_trans ?_ alt) D
    exact add_nonneg (mul_nonneg (add_nonneg M0.le u0) v0) (mul_nonneg (add_nonneg L0.le u0) w0)
  -- the views through piercing points
  have pierce1 : c i * (L + u) ≤ (1 - c i - c k) * (M + u) + c k * (v - w) := by
    have h := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun l => ∑ m, q l m - 1) c nine hq
      (fun _ => rfl) hc B hN i k j hik hjk.symm hij _ rfl
    simp only [← hp] at h
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm (p i) (p j)] at h
    rw [eL, eM, eu, ev, ew]; linarith only [h]
  have pierce2 : c j * (M + u) ≤ (1 - c j - c k) * (L + u) + c k * (w - v) := by
    have h := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun l => ∑ m, q l m - 1) c nine hq
      (fun _ => rfl) hc B hN j k i hjk hik.symm hij.symm _ rfl
    simp only [← hp] at h
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm (p i) (p j)] at h
    rw [eL, eM, eu, ev, ew]; linarith only [h]
  -- the sides of the piercing points
  have side : ∀ a b, a ≠ b → c a * (⟪p a, p a⟫ + ⟪p b, p b⟫ - 2 * ⟪p a, p b⟫) ≤ ⟪p b, p b⟫ - ⟪p a, p b⟫ := by
    intro a b hab
    have h := piercingNumberAndSideForCoordinatesBelowOne x q (fun l => ∑ m, q l m - 1) c faces hq
      (fun _ => rfl) hc B hN a b hab
    have e : ![x 0, x 1, x 2] a - ![x 0, x 1, x 2] b = p a - p b := by rw [hp, hp]; exact (sub_sub_sub_cancel_right _ _ _).symm
    have e' : ![x 0, x 1, x 2] b - ![x 0, x 1, x 2] a = p b - p a := by rw [hp, hp]; exact (sub_sub_sub_cancel_right _ _ _).symm
    rw [e, e', ← hp, ← real_inner_self_eq_norm_sq] at h
    simp only [inner_sub_left, inner_sub_right, real_inner_comm (p a) (p b)] at h
    linarith only [h]
  have s0 : 0 < L + u := add_pos_of_pos_of_nonneg L0 u0
  have z0 : 0 < M + u := add_pos_of_pos_of_nonneg M0 u0
  have X0 : 0 ≤ v + Γ * u := add_nonneg v0 (mul_nonneg Γ0 u0)
  have Y0 : 0 ≤ w + Γ * u := add_nonneg w0 (mul_nonneg Γ0 u0)
  have alt' : (L + u) * (w + Γ * u) ≤ (M + u) * (Γ * (L + u) - (v + Γ * u)) := by linear_combination alt
  have XG : v + Γ * u ≤ Γ * (L + u) :=
    sub_nonneg.1 (nonneg_of_mul_nonneg_right ((mul_nonneg s0.le Y0).trans alt') z0)
  have low : A * (L + u) ≤ M + u := by
    rcases hA with h | h
    · refine side_lower (p := c i) s0 (by linarith only [S, cj, ck]) ?_ h
      have k := side i j hij
      rw [eL, eM, eu]; linarith only [k]
    · refine lower_bound (p := c i) (k := c k) (Γ := Γ) (X := v + Γ * u) (Y := w + Γ * u) s0 ck.le
        (by linarith only [S, cj]) XG Y0 ?_ h
      linear_combination pierce1
  have up : M + u ≤ E * (L + u) := by
    rcases hE with h | h
    · refine side_upper (j := c j) s0 cj ?_ h
      have k := side j i hij.symm
      rw [real_inner_comm (p i) (p j)] at k
      rw [eL, eM, eu]; linarith only [k]
    · refine upper_bound (j := c j) (k := c k) (Γ := Γ) (X := v + Γ * u) (Y := w + Γ * u) s0 z0 ck.le
        (by linarith only [S, ci]) X0 E0 alt' ?_ h
      linear_combination pierce2
  obtain ⟨r1, r2⟩ := cuts_of_bounds s0 z0 X0 Y0 alt' low up
  rw [← eL, ← eM, ← eu, ← ev, ← ew]
  exact ⟨by linear_combination r1, by linear_combination r2⟩

/-- The product of two combinations of three vectors, as a sum over their Gram matrix. -/
theorem inner_sum_sum (p : Fin 3 → ℝ³) (α β : Fin 3 → ℝ) :
    ⟪∑ a, α a • p a, ∑ b, β b • p b⟫ = ∑ a, ∑ b, α a * β b * ⟪p a, p b⟫ := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

/-- **The test with two directed corners.** -/
theorem _root_.MinimalityExtra.twoDirectedCornersWithLinearRowsForCoordinatesBelowOne :
    TwoDirectedCornersWithLinearRowsForCoordinatesBelowOne := by
  intro x q faces hq B G hG n hn m o r hmo hmr hor guard m' o' r' hmo' hmr' hor' guard' test
  by_contra hN
  obtain ⟨t, f, g0, H⟩ := exists_solid (nine_of_ten faces) hq
  obtain ⟨h, hh⟩ := faces {3, 4, 5} (by decide)
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → ℝ³, ∀ l, p l = ![x 0, x 1, x 2] l - x 6 := ⟨_, fun _ => rfl⟩
  have rows : LinearRowsAtTheTip q n (fun a b => ⟪p a, p b⟫) := by
    refine ⟨fun a b => real_inner_comm _ _, fun a => ?_, fun a b hab => ?_, fun c hc a b d hab hbd had => ⟨?_, ?_⟩⟩
    · change 0 < ⟪p a, p a⟫
      rw [hp]; exact real_inner_self_pos.2 (sub_ne_zero.2 (by fin_cases a <;> exact H.injective.ne (by decide)))
    · obtain ⟨d, had, hbd⟩ := RightAngledComparison.third hab
      change ⟪p a, p b⟫ ≤ 0
      rw [hp, hp]; exact no_acute_perm (i := a) (j := b) (k := d) hab (by omega) (by omega) H hh hN B
    · have k := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun l => ∑ m, q l m - 1) c (nine_of_ten faces) hq
        (fun _ => rfl) hc B hN a b d hab hbd had _ rfl
      simp only [← hp] at k
      simp only [inner_add_right, real_inner_smul_right] at k
      exact k
    · intro Γ hΓ A E hA E0 hE
      refine MinimalityExtra.twoCutsFromAnAltitudeForCoordinatesBelowOne x q faces hq B hN a b d hab hbd had p hp c hc
        (G a) (G b) (hG a) (hG b) Γ ?_ A E hA E0 hE
      rcases hΓ with ⟨s, le⟩ | ⟨s, le⟩
      · exact .inl ⟨by rwa [hp, ← hn], le⟩
      · exact .inr ⟨by rwa [hp, ← hn], le⟩
  -- the comparisons at a corner
  have corner : ∀ (m o r : Fin 3), m ≠ o → m ≠ r → o ≠ r → 0 < ⟪G m, ![x 3, x 4, x 5] m - ![x 0, x 1, x 2] o⟫ →
      0 < ∑ a, ∑ b, (q r - Pi.single m 1 : Fin 3 → ℝ) a * (q m - Pi.single o 1 : Fin 3 → ℝ) b * ⟪p a, p b⟫ →
      0 < ∑ a, ∑ b, (q m - q r) a * (q m - Pi.single o 1 : Fin 3 → ℝ) b * ⟪p a, p b⟫ → False := by
    intro m o r hmo hmr hor guard h1 h2
    have eq' : ∀ a, ∑ l, q a l • p l = ![x 3, x 4, x 5] a - x 6 := fun a => by simp only [hp, hq a]
    have one : ∀ a : Fin 3, ∑ l, (Pi.single a 1 : Fin 3 → ℝ) l • p l = p a := fun a => by
      simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have sub : ∀ y z : Fin 3 → ℝ, ∑ l, (y - z) l • p l = ∑ l, y l • p l - ∑ l, z l • p l := fun y z => by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    have eV : ∑ l, (q m - Pi.single o 1 : Fin 3 → ℝ) l • p l = ![x 3, x 4, x 5] m - ![x 0, x 1, x 2] o := by
      rw [sub, eq', one, hp]; abel
    have e0 : ∑ l, (q r - Pi.single m 1 : Fin 3 → ℝ) l • p l = (![x 3, x 4, x 5] r - x 6) - (![x 0, x 1, x 2] m - x 6) := by
      rw [sub, eq', one, hp]
    have e1 : ∑ l, (q m - q r) l • p l = (![x 3, x 4, x 5] m - x 6) - (![x 3, x 4, x 5] r - x 6) := by
      rw [sub, eq', eq']
    rw [← inner_sum_sum, e0, eV, inner_sub_left, sub_pos] at h1
    rw [← inner_sum_sum, e1, eV, inner_sub_left, sub_pos] at h2
    exact hN (locallyRupertForAViewAtADirectedCorner x q faces hq B m o r hmo hmr hor (G m) (hG m) _ rfl guard h1 h2)
  rcases test _ rows with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact corner m o r hmo hmr hor guard h1 h2
  · exact corner m' o' r' hmo' hmr' hor' guard' h1 h2

end MinimalityExtra.TwoCuts
