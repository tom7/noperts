module

public import MinimalityExtra.RightAngledComparison
public import MinimalityExtra.CappedOctahedron.Statements1

/-!
# The lengths for an arbitrary tip

- `triangleOnThreeAxesInNarrowSolidRupert`, `longTriangleOnThreeAxesIsRupert`: solids that contain a triangle with its corners on three perpendicular axes. The origin of the axes need not be in the solid.
- `lengthsForAnArbitraryTipOfANopert`: the type of the Septopert with an arbitrary tip, in the coordinates of the right-angled tip.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.TipLengthsAnyTip

open TipPiercing TipLengths RightAngledComparison

/-! ## The triangle on three axes -/

section Axes

variable {V : Finset ℝ³} {e : Fin 3 → ℝ³} {L : Fin 3 → ℝ} {o : ℝ³}

/-- The hull of three points on the axes and a point outside of their plane has inner points. -/
theorem solid_of_tip (he : Orthonormal ℝ e) (hL : ∀ l, 0 < L l) (hc : ∀ l, o + L l • e l ∈ convexHull ℝ (V : Set ℝ³)) {s : Fin 3 → ℝ} (hs : ∑ l, s l < 1)
    (hv : o + ∑ l, s l • L l • e l ∈ convexHull ℝ (V : Set ℝ³)) : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty := by
  by_contra h
  obtain ⟨u, hu, k⟩ := FlatRupert.exists_normal (fun i : Option (Fin 3) => i.elim (o + ∑ l, s l • L l • e l) fun l => o + L l • e l) fun h' =>
    h (h'.mono (interior_mono (convexHull_min (by rintro _ ⟨i, rfl⟩; cases i with | none => exact hv | some l => exact hc l) (convex_convexHull ℝ _))))
  have k1 : ∀ l, L l * ⟪u, e l⟫ = ∑ m, s m * (L m * ⟪u, e m⟫) := fun l => by
    have := k (some l) none
    simp only [Option.elim, add_sub_add_left_eq_sub, inner_sub_right, inner_sum, real_inner_smul_right] at this
    linarith
  have k2 : ∑ m, s m * (L m * ⟪u, e m⟫) = 0 := by
    obtain ⟨c, hc⟩ : ∃ c, c = ∑ m, s m * (L m * ⟪u, e m⟫) := ⟨_, rfl⟩
    have : c = (∑ m, s m) * c := by
      conv_lhs => rw [hc]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by rw [k1 m, ← hc]
    rw [← hc]
    exact (mul_eq_zero.1 (by linarith : (1 - ∑ m, s m) * c = 0)).resolve_left (by linarith)
  have k' : ∀ l, ⟪e l, u⟫ = 0 := fun l => by
    rw [real_inner_comm]; exact (mul_eq_zero.1 ((k1 l).trans k2)).resolve_left (hL l).ne'
  let b := OrthonormalBasis.mk he (he.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have : u = 0 := by
    rw [← b.sum_repr u]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [b.repr_apply_apply, OrthonormalBasis.coe_mk, k', zero_smul]
  rw [this, norm_zero] at hu; norm_num at hu

/-- The numbers for the short width: `N` is the length of the side `PQ`. -/
theorem short_numbers {m M N S a : ℝ} (m0 : 0 < m) (h : m ≤ M) (N0 : 0 < N) (hN : N ^ 2 = M ^ 2 + m ^ 2) (hS : M * m < S) (ha : a ≤ (√2 - 1) / 2 * m) : m + a * N ^ 2 / S < N := by
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r0 : 0 < √2 := by positivity
  have r1 : 1 < √2 := by rw [Real.lt_sqrt] <;> norm_num
  have M0 : 0 < M := m0.trans_le h
  have S0 : 0 < S := (mul_pos M0 m0).trans hS
  have h1 : √2 * m ≤ N := le_of_sq_le_sq (by rw [mul_pow, r2, hN]; nlinarith only [m0, h]) N0.le
  have h2 : N ≤ √2 * M := le_of_sq_le_sq (by rw [mul_pow, r2, hN]; nlinarith only [m0, h]) (by positivity)
  have h3 : (√2 - 1) * N ≤ √2 * (N - m) := by linarith
  have h4 : (√2 - 1) * N * N ≤ √2 * (N - m) * (√2 * M) := mul_le_mul h3 h2 N0.le ((mul_nonneg (by linarith) N0.le).trans h3)
  have h5 : (√2 - 1) / 2 * N ^ 2 ≤ (N - m) * M := by
    have : √2 * (N - m) * (√2 * M) = 2 * ((N - m) * M) := by linear_combination (N - m) * M * r2
    linarith
  have h6 : 0 < N - m := by nlinarith only [m0, r1, h1]
  have h7 : a * N ^ 2 < (N - m) * S := by
    have a1 := mul_le_mul_of_nonneg_right ha (sq_nonneg N)
    have a2 := mul_le_mul_of_nonneg_left h5 m0.le
    have a3 := mul_lt_mul_of_pos_left hS h6
    linarith
  linarith [(div_lt_iff₀ S0).2 h7]

theorem _root_.MinimalityExtra.triangleOnThreeAxesInNarrowSolidRupert : TriangleOnThreeAxesInNarrowSolidRupert := by
  intro V e L o a he hL hI hc i j k hij hjk hik h hV ha
  have m0 := hL k
  have M0 := hL j
  have i0 := hL i
  obtain ⟨p1, p2⟩ := triangle_products (o := o) he hij hjk hik (L i) (L j) (L k)
  have p3 := (triangle_products (o := o) he hjk.symm hij.symm hik.symm (0 : ℝ) (L j) (L i)).2
  have q1 := (triangle_products (o := o) he hik hjk.symm hij (L i) (L k) (L j)).1
  obtain ⟨N, hN⟩ : ∃ N, N = ‖(o + L k • e k) - (o + L j • e j)‖ := ⟨_, rfl⟩
  rw [← hN] at p2
  have N0 : 0 < N := lt_of_le_of_ne (hN ▸ norm_nonneg _) fun h0 => by rw [← h0] at p2; nlinarith only [m0, p2]
  obtain ⟨S, S0, hS⟩ : ∃ S, 0 < S ∧ S ^ 2 = N ^ 2 * L i ^ 2 + L j ^ 2 * L k ^ 2 := ⟨√(N ^ 2 * L i ^ 2 + L j ^ 2 * L k ^ 2), by positivity, Real.sq_sqrt (by positivity)⟩
  have hS' : L j * L k < S := by
    refine lt_of_pow_lt_pow_left₀ 2 S0.le ?_
    rw [hS, mul_pow]; linarith [show 0 < N ^ 2 * L i ^ 2 by positivity]
  refine triangleHoldsBoxAroundShadowIsRupert V ![e k, e i] (o + L j • e j) (o + L k • e k) (o + L i • e i) S a (L k) (two_axes he hik) hI (hc j) (hc k) (hc i)
    (by rw [p1]; positivity) (by rw [q1]; positivity) S0 ?_ hV ?_
  · rw [← hN, p1, p3, hS, p2]; ring
  · rw [← hN]; exact short_numbers m0 h N0 p2 hS' ha

theorem long_aux' (he : Orthonormal ℝ e) (hL : ∀ l, 0 < L l) (hI : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (hc : ∀ l, o + L l • e l ∈ convexHull ℝ (V : Set ℝ³)) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (h : L k ≤ L j) (hV : ∀ v ∈ V, ∀ w ∈ V, ⟪e k, w - v⟫ ≤ L k ∧ ⟪e j, w - v⟫ ≤ L j) (h1 : (2 + √2) * L j ≤ L i) : IsRupert V := by
  have m0 := hL k
  have M0 := hL j
  have i0 := hL i
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r0 : 0 < √2 := by positivity
  obtain ⟨p1, p2⟩ := triangle_products (o := o) he hij hjk hik (L i) (L j) (L k)
  have p3 := (triangle_products (o := o) he hjk.symm hij.symm hik.symm (0 : ℝ) (L j) (L i)).2
  have q1 := (triangle_products (o := o) he hik hjk.symm hij (L i) (L k) (L j)).1
  obtain ⟨N, hN⟩ : ∃ N, N = ‖(o + L k • e k) - (o + L j • e j)‖ := ⟨_, rfl⟩
  rw [← hN] at p2
  have N0 : 0 < N := lt_of_le_of_ne (hN ▸ norm_nonneg _) fun h0 => by rw [← h0] at p2; nlinarith only [m0, p2]
  obtain ⟨S, S0, hS⟩ : ∃ S, 0 < S ∧ S ^ 2 = N ^ 2 * L i ^ 2 + L j ^ 2 * L k ^ 2 := ⟨√(N ^ 2 * L i ^ 2 + L j ^ 2 * L k ^ 2), by positivity, Real.sq_sqrt (by positivity)⟩
  have hS' : N * L i < S := by
    refine lt_of_pow_lt_pow_left₀ 2 S0.le ?_
    rw [hS, mul_pow]; linarith [show 0 < L j ^ 2 * L k ^ 2 by positivity]
  have hk : √2 * L k ≤ N := by
    refine le_of_sq_le_sq ?_ N0.le
    rw [mul_pow, r2, p2]; linarith [pow_le_pow_left₀ m0.le h 2]
  refine triangleHoldsBoxAroundShadowIsRupert V ![e k, e j] (o + L j • e j) (o + L k • e k) (o + L i • e i) S (L j) (L k) (two_axes he hjk) hI (hc j) (hc k) (hc i)
    (by rw [p1]; positivity) (by rw [q1]; positivity) S0 ?_ hV ?_
  · rw [← hN, p1, p3, hS, p2]; ring
  · rw [← hN]
    have k1 : L j * N ^ 2 / S < (1 - √2 / 2) * N := by
      rw [div_lt_iff₀ S0]
      have t : 0 < 1 - √2 / 2 := by nlinarith only [r2, r0]
      have e1 : (1 - √2 / 2) * (2 + √2) = 1 := by linear_combination (-1 / 2) * r2
      have a1 := mul_le_mul_of_nonneg_left h1 (mul_pos t (pow_pos N0 2)).le
      have a2 := mul_lt_mul_of_pos_left hS' (mul_pos t N0)
      have a3 : (1 - √2 / 2) * N ^ 2 * ((2 + √2) * L j) = L j * N ^ 2 := by linear_combination N ^ 2 * L j * e1
      linarith
    have k2 : L k ≤ √2 / 2 * N := by
      have := mul_le_mul_of_nonneg_left hk r0.le
      have e2 : √2 * (√2 * L k) = 2 * L k := by linear_combination L k * r2
      linarith
    linarith

theorem _root_.MinimalityExtra.longTriangleOnThreeAxesIsRupert : LongTriangleOnThreeAxesIsRupert := by
  intro V e L o he hL hI hc i h
  obtain ⟨j, k, hij, hjk, hik⟩ := TipLengths.others i
  rcases le_total (L k) (L j) with g | g
  · exact long_aux' he hL hI hc hij hjk hik g (fun v hv w hw => ⟨(h k hik.symm).1 v hv w hw, (h j hij.symm).1 v hv w hw⟩) (h j hij.symm).2
  · exact long_aux' he hL hI hc hik hjk.symm hij g (fun v hv w hw => ⟨(h j hij.symm).1 v hv w hw, (h k hik.symm).1 v hv w hw⟩) (h k hik.symm).2

end Axes

/-! ## The solid with an arbitrary tip -/

section Tip

variable {x : Fin 7 → ℝ³} {O v : ℝ³} {b : Fin 3 → ℝ³} {τ R W : Fin 3 → ℝ} {q : Fin 3 → Fin 3 → ℝ} {F : ℝ}

/-- Along an axis where the tip has a coordinate that is not negative, the coordinates of `x 3`, `x 4`, `x 5` are less than 1. -/
theorem lt_one_all (T : Tip x O b v τ q R W F) {l : Fin 3} (h : 0 ≤ τ l) (n : Fin 3) : q n l < 1 := by
  obtain ⟨t, f, g, H⟩ := exists_solid T.nopert.faces T.coordinates
  have a : q n l + R n / F * τ l < 1 := (all_coordinates H (H.positive T.nopert.positive) n l).2
  have := mul_nonneg (div_pos (T.R0 n) T.F0).le h
  linarith

/-- No coordinate of the tip is larger than 1. -/
theorem tip_le_one (T : Tip x O b v τ q R W F) (l : Fin 3) : τ l ≤ 1 := by
  by_contra! c
  obtain ⟨j, k, hlj, hjk, hlk⟩ := TipLengths.others l
  have key : ∀ {j k : Fin 3}, l ≠ j → j ≠ k → l ≠ k → 0 ≤ τ j := fun {j k} hlj hjk hlk => by
    by_contra! d
    have a := T.angle hlj
    rw [T.dot_vv hlj hjk hlk] at a
    have a1 := mul_pos (T.W0 l) (mul_pos (one_pos.trans c) (sub_pos.2 c))
    have a2 := mul_pos (T.W0 j) (neg_pos.2 d)
    have a3 := mul_nonneg (T.W0 j).le (sq_nonneg (τ j))
    have a4 := mul_nonneg (T.W0 k).le (sq_nonneg (τ k))
    linarith only [a, a1, a2, a3, a4]
  have := T.hF hlj hjk hlk
  linarith [T.F0, key hlj hjk hlk, key hlk hjk.symm hlj]

/-- All seven coordinates on one axis are between two bounds. -/
theorem coordinate (T : Tip x O b v τ q R W F) {l : Fin 3} {lo hi : ℝ} (h0 : lo ≤ 0) (h1 : 1 ≤ hi) (ht : lo ≤ τ l ∧ τ l ≤ hi) (hq : ∀ n, q n l ≤ hi) (n : Fin 7) : ∃ c, lo ≤ c ∧ c ≤ hi ∧ ⟪b l, x n - O⟫ = c * W l := by
  obtain ⟨j, k, hlj, hjk, hlk⟩ := TipLengths.others l
  have base : ∀ m, ∃ c, lo ≤ c ∧ c ≤ hi ∧ ⟪b l, ![x 0, x 1, x 2] m - O⟫ = c * W l := fun m => by
    have e : ![x 0, x 1, x 2] m - O = b m := (congrFun T.hb m).symm
    rw [e]
    by_cases c : l = m
    · exact ⟨1, by linarith, h1, by rw [← c, T.sq, one_mul]⟩
    · exact ⟨0, h0, by linarith, by rw [T.right l m c, zero_mul]⟩
  have top : ∀ m, ∃ c, lo ≤ c ∧ c ≤ hi ∧ ⟪b l, ![x 3, x 4, x 5] m - O⟫ = c * W l := fun m =>
    ⟨q m l, h0.trans (T.positive m l).le, hq m, by rw [T.hq m hlj hjk hlk, real_inner_comm, T.dot hlj hlk, mul_comm]⟩
  have tip : ∃ c, lo ≤ c ∧ c ≤ hi ∧ ⟪b l, x 6 - O⟫ = c * W l := ⟨τ l, ht.1, ht.2, by rw [← T.hv, real_inner_comm, T.dot_v, mul_comm]⟩
  fin_cases n
  exacts [base 0, base 1, base 2, top 0, top 1, top 2, tip]

theorem width_le (T : Tip x O b v τ q R W F) {L : Fin 3 → ℝ} (hL : ∀ l, 0 < L l) (hW : ∀ l, W l = L l ^ 2) {l : Fin 3} {lo hi : ℝ} (h0 : lo ≤ 0) (h1 : 1 ≤ hi) (ht : lo ≤ τ l ∧ τ l ≤ hi) (hq : ∀ n, q n l ≤ hi) :
    ∀ p ∈ Finset.univ.image x, ∀ w ∈ Finset.univ.image x, ⟪(L l)⁻¹ • b l, w - p⟫ ≤ L l * (hi - lo) := by
  intro p hp w hw
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hw
  obtain ⟨c, c0, c1, hc⟩ := coordinate T h0 h1 ht hq m
  obtain ⟨d, d0, d1, hd⟩ := coordinate T h0 h1 ht hq n
  have l0 := hL l
  have : ⟪(L l)⁻¹ • b l, x n - x m⟫ = L l * (d - c) := by
    rw [real_inner_smul_left, ← sub_sub_sub_cancel_right _ _ O, inner_sub_right, hc, hd, hW]; field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left (by linarith) l0.le

theorem two_of_three : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → ∀ m, m ≠ i → m = j ∨ m = k := by decide

theorem width_one (T : Tip x O b v τ q R W F) {L : Fin 3 → ℝ} (hL : ∀ l, 0 < L l) (hW : ∀ l, W l = L l ^ 2) {l : Fin 3} (h : 0 ≤ τ l) :
    ∀ p ∈ Finset.univ.image x, ∀ w ∈ Finset.univ.image x, ⟪(L l)⁻¹ • b l, w - p⟫ ≤ L l := by
  have := width_le T hL hW le_rfl le_rfl ⟨h, tip_le_one T l⟩ fun n => (lt_one_all T h n).le
  simpa using this

theorem _root_.MinimalityExtra.lengthsForAnArbitraryTipOfANopert : LengthsForAnArbitraryTipOfANopert := by
  intro x O τ q L h hp hN h1 h2 h3 hq hL i j k hij hjk hik hk
  have T := Nopert.tip ⟨h, hp, fun c => hN c.isRupert⟩ h1 h2 h3 hq (R := fun i => ∑ l, q i l - 1) (fun _ => rfl) (W := fun l => ‖![x 0, x 1, x 2] l - O‖ ^ 2) fun _ => rfl
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → ℝ³, b = fun l => ![x 0, x 1, x 2] l - O := ⟨_, rfl⟩
  rw [← hb] at T
  have hW : ∀ l, ‖![x 0, x 1, x 2] l - O‖ ^ 2 = L l ^ 2 := fun l => by rw [hL]
  have L0 : ∀ l, 0 < L l := fun l => by
    have := T.W0 l
    rw [hL]; exact lt_of_le_of_ne (norm_nonneg _) fun h0 => by rw [← h0] at this; norm_num at this
  have he : Orthonormal ℝ fun l => (L l)⁻¹ • b l := by
    rw [orthonormal_iff_ite]
    intro l m
    have := L0 l
    rw [real_inner_smul_left, real_inner_smul_right]
    split_ifs with c
    · rw [← c, T.sq, hW]; field_simp
    · rw [T.right l m c]; ring
  have back : ∀ l, L l • (L l)⁻¹ • b l = b l := fun l => by rw [smul_smul, mul_inv_cancel₀ (L0 l).ne', one_smul]
  have mem : ∀ n, x n ∈ convexHull ℝ ((Finset.univ.image x : Finset ℝ³) : Set ℝ³) := fun n => subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem x (Finset.mem_univ n)))
  have ends : ∀ l, O + L l • (L l)⁻¹ • b l ∈ convexHull ℝ ((Finset.univ.image x : Finset ℝ³) : Set ℝ³) := fun l => by
    rw [back, hb]
    simp only [add_sub_cancel]
    fin_cases l
    exacts [mem 0, mem 1, mem 2]
  have hI := solid_of_tip he L0 ends h3 (by simp only [back]; rw [hb, ← h2, add_sub_cancel]; exact mem 6)
  have jk := two_of_three hij hjk hik
  refine ⟨fun hj => ?_, fun hkj hi => ?_, fun hkj hi M hM hqM => ?_⟩
  · by_contra! c
    refine hN (longTriangleOnThreeAxesIsRupert _ _ L O he L0 hI ends i fun m hm => ?_)
    have r : (0 : ℝ) ≤ 2 + √2 := by positivity
    rcases jk m hm with rfl | rfl
    · exact ⟨width_one T L0 hW hj, (mul_le_mul_of_nonneg_left (le_max_left _ _) r).trans c⟩
    · exact ⟨width_one T L0 hW hk, (mul_le_mul_of_nonneg_left (le_max_right _ _) r).trans c⟩
  · by_contra! c
    exact hN (triangleOnThreeAxesInNarrowSolidRupert _ _ L O _ he L0 hI ends i j k hij hjk hik hkj (fun p hp w hw => ⟨width_one T L0 hW hk p hp w hw, width_one T L0 hW hi p hp w hw⟩) c)
  · by_contra! c
    exact hN (triangleOnThreeAxesInNarrowSolidRupert _ _ L O _ he L0 hI ends i j k hij hjk hik hkj
      (fun p hp w hw => ⟨width_one T L0 hW hk p hp w hw, width_le T L0 hW hi hM ⟨le_rfl, by linarith⟩ hqM p hp w hw⟩) c)

end Tip

end MinimalityExtra.TipLengthsAnyTip
