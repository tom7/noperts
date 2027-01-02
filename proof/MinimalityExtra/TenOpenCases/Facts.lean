module

public import MinimalityExtra.TenOpenCases.RightAngledPoint
public import MinimalityExtra.PiercingSumOne.WrongSign
public import MinimalityExtra.ShortConditions
public import MinimalityExtra.NearSide.NearSideLocally
public import MinimalityExtra.LongEdges.FlatOverTheBase

/-!
# The facts that the open cases may use

Every field of the structures in `CappedOctahedron.Statements15` follows from "not locally Rupert" or "not Rupert". The theorems on local passages are about seven points `x` with outer normals. `Chart.ten`
and `Chart.normals` translate the normal form into this language.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.CappedOctahedronCases

open MinimalityExtra
open MinimalityExtra.TipPiercing (pts image_pts Shape Coordinates)
open MinimalityExtra.SixVertices (coef coef_pos coef_sum closed)

variable {p : Fin 3 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ}

/-! ## The translation -/

theorem exists_vector (hp : LinearIndependent ℝ p) (a : Fin 3 → ℝ) : ∃ m : ℝ³, ∀ l, ⟪m, p l⟫ = a l := by
  obtain ⟨N, hN⟩ := Robust.exists_dual hp
  refine ⟨∑ l, a l • N l, fun l => ?_⟩
  rw [sum_inner]
  simp only [real_inner_smul_left]
  fin_cases l <;> simp [hN]

theorem inner_A (m : ℝ³) (i : Fin 3) : ⟪m, ∑ j, q i j • p j⟫ = ∑ j, q i j * ⟪m, p j⟫ := by simp only [inner_sum, real_inner_smul_right]

theorem edge_eq (l : Fin 3) : ![pts p q 0, pts p q 1, pts p q 2] l - pts p q 6 = p l := by fin_cases l <;> exact sub_zero _

theorem base_eq (l : Fin 3) : ![pts p q 0, pts p q 1, pts p q 2] l = p l := by fin_cases l <;> rfl

theorem far_eq (l : Fin 3) : ![pts p q 3, pts p q 4, pts p q 5] l - pts p q 6 = ∑ m, q l m • p m := by fin_cases l <;> exact sub_zero _

theorem far_eq' (l : Fin 3) : ![pts p q 3, pts p q 4, pts p q 5] l = ∑ m, q l m • p m := by fin_cases l <;> rfl

theorem Chart.coords (_ : Chart p q n c) : ∀ i, ![pts p q 3, pts p q 4, pts p q 5] i - pts p q 6 = ∑ j, q i j • (![pts p q 0, pts p q 1, pts p q 2] j - pts p q 6) := fun i => by
  simp only [edge_eq, far_eq]

theorem outer_of_values {s : Finset (Fin 7)} {m : ℝ³} {d : ℝ} (h1 : ∀ i ∈ s, ⟪m, pts p q i⟫ = d) (h2 : ∀ i, i ∉ s → ⟪m, pts p q i⟫ < d) : IsOuterNormal (pts p q) s m :=
  fun i hi j => ⟨fun hj => (h1 j hj).trans (h1 i hi).symm, fun hj => (h2 j hj).trans_eq (h1 i hi).symm⟩

/-- The tenth face. -/
theorem Chart.top {h : Fin 3 → ℝ} (_ : Chart p q n c) (hh : ∀ l, h l < 1 ∧ ∑ m, h m * q l m = 1) {m : ℝ³} (hm : ∀ l, ⟪m, p l⟫ = h l) : IsOuterNormal (pts p q) {3, 4, 5} m := by
  have A : ∀ i, ⟪m, ∑ j, q i j • p j⟫ = 1 := fun i => by rw [inner_A, ← (hh i).2]; exact sum_congr rfl fun j _ => by rw [hm, mul_comm]
  refine outer_of_values (d := 1) (fun i hi => ?_) fun i hi => ?_
  · fin_cases i <;> first | exact absurd hi (by decide) | exact A _
  · fin_cases i <;> first | exact absurd (by decide) hi | exact (hm _).trans_lt (hh _).1 | (change ⟪m, (0 : ℝ³)⟫ < 1; rw [inner_zero_right]; exact one_pos)

/-- The normals of the faces `p i`, `A j`, `A k`. -/
theorem Chart.normal (S : Chart p q n c) (i : Fin 3) {m : ℝ³} (hm : ∀ l, ⟪m, p l⟫ = n i l) : IsOuterNormal (pts p q) (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) m := by
  have H := S.shape
  have A : ∀ l, ⟪m, ∑ j, q l j • p j⟫ = ∑ j, n i j * q l j := fun l => by rw [inner_A]; exact sum_congr rfl fun j _ => by rw [hm, mul_comm]
  have b : ∀ l, i ≠ l → ⟪m, p l⟫ < 1 := fun l h => (hm l).trans_lt (S.faces.2.2.2.2.2.1 i l h).1
  have a : ∀ l, i ≠ l → ⟪m, ∑ j, q l j • p j⟫ = 1 := fun l h => (A l).trans (S.faces.2.2.2.2.2.1 i l h).2
  have a' : ⟪m, ∑ j, q i j • p j⟫ < 1 := (A i).trans_lt (S.faces.2.2.2.2.2.2 i)
  have b' : ⟪m, p i⟫ = 1 := (hm i).trans (S.faces.2.2.2.2.1 i)
  have z : ⟪m, pts p q 6⟫ < 1 := by change ⟪m, (0 : ℝ³)⟫ < 1; rw [inner_zero_right]; exact one_pos
  refine outer_of_values (d := 1) (fun l hl => ?_) fun l hl => ?_
  · fin_cases i <;> fin_cases l <;> first | exact absurd hl (by decide) | exact b' | exact a _ (by decide)
  · fin_cases i <;> fin_cases l <;> first | exact absurd (by decide) hl | exact z | exact a' | exact b _ (by decide)

/-- All ten faces. -/
theorem Chart.ten (S : Chart p q n c) : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal (pts p q) s m := by
  intro s hs
  by_cases h : s = {3, 4, 5}
  · obtain ⟨h', hh⟩ := EdgeShadowRules.top_exists S.shape
    obtain ⟨m, hm⟩ := exists_vector S.independent h'
    exact ⟨m, h ▸ S.top hh hm⟩
  · exact S.outer_normals s (by simp only [mem_insert, mem_singleton] at hs ⊢; tauto)

/-- The three scaled normals. -/
theorem Chart.normals (S : Chart p q n c) : ∃ G : Fin 3 → ℝ³, (∀ i l, ⟪G i, p l⟫ = n i l) ∧ ∀ i, IsOuterNormal (pts p q) (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) (G i) := by
  choose G hG using fun i => exists_vector S.independent (n i)
  exact ⟨G, hG, fun i => S.normal i (hG i)⟩

theorem not_locally (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) : ¬ IsLocallyRupert (univ.image (pts p q)) := by rwa [image_pts]

theorem Chart.piercing (S : Chart p q n c) (i : Fin 3) : c i = q i i / (∑ l, q i l - 1) := by rw [← S.shape.diag i, mul_div_cancel_right₀ _ (R_pos S.shape i).ne']

theorem entry_eq (i l : Fin 3) : entry q c i l = coef q c i l := rfl

theorem ordered {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (v : Fin 3 → ℝ) : ∑ m, v m = v i + v j + v k := by
  rw [Fin.sum_univ_three]; revert hij hjk hik
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> ring

theorem third {i j : Fin 3} (hij : i ≠ j) : ∃ k, j ≠ k ∧ i ≠ k := by revert i j; decide

/-! ## Coordinates less than one -/

theorem Chart.normal_add_le (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hq : ∀ i l, i ≠ l → q i l < 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : n i j + n i k ≤ 1 := by
  by_contra! h
  obtain ⟨G, hG, GN⟩ := S.normals
  refine not_locally hL (locallyForBaseNormalSumAboveOne _ q S.ten S.coords hq i j k hij hjk hik ?_ (G i) (GN i) ?_)
  · have H := S.shape
    rcases le_total (c k) (c j) with h | h
    · left; rw [← H.diag k]; exact (mul_le_mul_of_nonneg_right h (R_pos H k).le).trans (H.off j k hjk).le
    · right; rw [← H.diag j]; exact (mul_le_mul_of_nonneg_right h (R_pos H j).le).trans (H.off k j hjk.symm).le
  · simp only [edge_eq, hG, S.shape.one]; exact h

theorem Chart.pair_le (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hq : ∀ i l, i ≠ l → q i l < 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h : c j ≤ c k) : 1 ≤ q i i + q i k := by
  by_contra! h1
  exact not_locally hL (locallyForPairBelowOneAndLargerPiercingNumber _ q c S.ten S.coords hq S.piercing i j k hij hjk hik h1 h)

theorem Chart.two_pairs (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hq : ∀ i l, i ≠ l → q i l < 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : 1 ≤ q i i + q i k ∨ 1 ≤ q j j + q j k := by
  by_contra! h
  exact not_locally hL (locallyForPairBelowOneAndSecondRow _ q S.ten S.coords hq i j k hij hjk hik h.1 (.inl h.2.le))

theorem Chart.arc_le (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hq : ∀ i l, i ≠ l → q i l < 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h : 0 < n i j) : ⟪p k, p j⟫ ≤ n i j * ⟪p k, p i⟫ := by
  by_contra! h1
  obtain ⟨H, hH⟩ := EdgeShadowRules.top_exists S.shape
  refine hL (tipArcRowLocally p q n c H i j k S.independent S.faces hH hq hij hjk hik h ?_)
  rw [inner_sub_right, real_inner_smul_right]; exact sub_pos.2 h1

theorem Chart.tip_angle (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hq : ∀ i l, i ≠ l → q i l < 1) {i j : Fin 3} (hij : i ≠ j) : ⟪p i, p j⟫ ≤ 0 := by
  simpa only [edge_eq] using noAcuteAngleAtTipOfNotLocally _ q S.ten S.coords hq (not_locally hL) i j hij

theorem Chart.base_angle (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hq : ∀ i l, i ≠ l → q i l < 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : 0 < ⟪p j - p i, p k - p i⟫ := by
  simpa only [base_eq] using (baseIsAcuteForCoordinatesBelowOne _ q S.ten S.coords hq (not_locally hL) i j k hij hjk hik).2

theorem Chart.normal_add_piercing_le (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hq : ∀ i l, i ≠ l → q i l < 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    n i j + n i k + c i ≤ 1 := by
  by_contra! h
  obtain ⟨G, hG, GN⟩ := S.normals
  refine not_locally hL (locallyForBaseNormalSumAbovePiercingComplement _ q c S.ten S.coords hq S.piercing i j k hij hjk hik (G i) (GN i) ?_)
  simp only [edge_eq, hG, S.shape.one]
  linarith

theorem Chart.normal_mul_le (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hq : ∀ i l, i ≠ l → q i l < 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    n i j * n i k ≤ c j * c k := by
  by_contra! h
  obtain ⟨G, hG, GN⟩ := S.normals
  refine not_locally hL (locallyForBaseNormalProductAbovePiercingProduct _ q c S.ten S.coords hq S.piercing i j k hij hjk hik (G i) (GN i) ?_)
  simp only [edge_eq, hG, S.shape.one]
  linarith

theorem Chart.tip_square (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hq : ∀ i l, i ≠ l → q i l < 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    0 ≤ ‖p j‖ ^ 2 + ⟪p i, p k⟫ := by
  by_contra! h
  exact not_locally hL (locallyForSquareTipEdgeBelowTipProduct _ q S.ten S.coords hq i j k hij hjk hik (by simpa only [edge_eq] using h))

theorem Chart.below_one (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hq : ∀ i l, i ≠ l → q i l < 1) : FactsBelowOne p q n c :=
  ⟨diagonalCoordinatesBelowOne _ q S.outer_normals S.coords hq (by simpa only [← S.piercing] using S.sum_le hL), fun _ _ => S.tip_angle hL hq, fun _ _ _ => S.base_angle hL hq, fun _ _ _ => S.normal_add_le hL hq, fun _ _ _ => S.normal_add_piercing_le hL hq, fun _ _ _ => S.normal_mul_le hL hq, fun _ _ _ => S.tip_square hL hq, fun _ _ _ => S.pair_le hL hq, fun _ _ _ => S.two_pairs hL hq, fun _ _ _ => S.arc_le hL hq⟩

theorem Chart.common_point (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hs : ∑ l, c l < 1) (small : ∀ i l, i ≠ l → entry q c i l < 1) {i l : Fin 3} (hil : i ≠ l) :
    0 < ⟪fromCommonPoint p c i, fromCommonPoint p c l⟫ ∧ ⟪fromCommonPoint p c i, fromCommonPoint p c l⟫ ≤ ‖fromCommonPoint p c i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  exact SixVertices.acute S.independent S.shape (fun h => hL h.self) hs rfl (fun _ => rfl) small hil

/-- The bounds for the lengths, if the solid is not Rupert. -/
theorem Chart.comparable (S : Chart p q n c) (hR : ¬ IsRupert (tipAndTwoTriangles p q)) (hq : ∀ i l, i ≠ l → q i l < 1) : ComparableLengths p := by
  have N : ¬ IsRupert (univ.image (pts p q)) := by rwa [image_pts]
  refine ⟨fun a b => ?_, fun a b c d hab => ?_, fun a b => ?_⟩ <;> by_contra! h
  · exact N (cappedOctahedronWithATipEdgeFiveTimesAnother _ q S.ten S.coords hq a b (by simpa only [edge_eq] using h))
  · exact N (cappedOctahedronWithABaseSideFourTimesAnother _ q S.ten S.coords hq a b c d hab (by simpa only [base_eq] using h))
  · exact N (cappedOctahedronWithAFlatAngleAtTheTip _ q S.ten S.coords hq a b (by simpa only [edge_eq] using h))

/-- **What every case may use**, for a solid that is not locally Rupert, not in the family and not near it. -/
theorem Chart.remaining (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hV : IsCappedOctahedron (tipAndTwoTriangles p q)) (hF : ¬ IsSimilarToAThreefoldSolid (tipAndTwoTriangles p q))
    (hN : ¬ IsNearTheSeptopertFamily (tipAndTwoTriangles p q)) (hC : (∀ i l, i ≠ l → q i l < 1) → ComparableLengths p) : RemainingSolid p q n c :=
  ⟨S.independent, S.faces, hL, hF, hN, threefold_of_symmetries hV hL hF, S.sum_le hL, S.below_one hL, hC, fun hs h _ _ => S.common_point hL hs h⟩

/-! ## No wrong sign -/

/-- Without a wrong sign the coordinates are less than `1`. -/
theorem Chart.coordinate_lt (S : Chart p q n c) (hn : Positive n) {i l : Fin 3} (hil : i ≠ l) : q i l < 1 := by
  obtain ⟨k, hlk, hik⟩ := third hil
  have h := (S.faces.2.2.2.2.2.1 l i hil.symm).2
  have pos := S.faces.1
  rw [ordered hil hlk hik, S.shape.one] at h
  linarith [mul_pos (hn l i hil.symm) (pos i i), mul_pos (hn l k hlk) (pos i k)]

theorem Chart.pair_sum (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hn : Positive n) {i l : Fin 3} (hil : i ≠ l) : 1 ≤ q i i + q i l :=
  (piercingPointsOfNotLocally _ q _ S.outer_normals S.coords (fun _ => rfl) (S.positive hn) (not_locally hL)).2.1 i l hil

theorem Chart.angle_le (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hn : Positive n) {i j : Fin 3} (hij : i ≠ j) : -(1 / 2 * (‖p i‖ * ‖p j‖)) ≤ ⟪p i, p j⟫ := by
  simpa only [edge_eq] using (tipAnglesOfSolidThatIsNotLocallyRupert _ q _ c S.outer_normals S.coords (fun _ => rfl) S.piercing (S.positive hn) (not_locally hL)).2 i j hij

theorem RightAngledPoint.is {P : Fin 3 → ℝ³} {t : Fin 3 → ℝ} (H : RightAngledPoint p q P t) : IsRightAngledPoint p q P t := ⟨H.right, H.edge, H.side, H.coordinates_pos, H.angle⟩

theorem LengthsOfANopert.remaining {P : Fin 3 → ℝ³} {t : Fin 3 → ℝ} (S : Chart p q n c) (T : RemainingSolid p q n c) (hn : Positive n) (H : RightAngledPoint p q P t) (L : LengthsOfANopert q P t) :
    RemainingSolidWithoutWrongSign p q n c P t :=
  { T with
    sign := hn
    pair_sum := fun _ _ => S.pair_sum T.not_locally hn
    angle_le := fun _ _ => S.angle_le T.not_locally hn
    point := H.is
    length_lt := fun h i j k h1 h2 h3 => (L.bounds i j k h1 h2 h3 (h k)).1 (h j)
    no_exchange := L.noExchange
    no_cycle := L.noCycle }

theorem Chart.sum_gt (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hn : Positive n) (hr : ∀ i j, i ≠ j → ⟪p i, p j⟫ = 0) : 3 / 4 < ∑ l, c l := by
  rw [Fin.sum_univ_three]
  exact lowerBoundForTheSumOfPiercingNumbers _ q _ c S.ten S.coords (fun _ => rfl) S.piercing (S.positive hn) (by simpa only [edge_eq] using hr) (not_locally hL)

theorem Chart.equal_lengths (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hn : Positive n) (hr : ∀ i j, i ≠ j → ⟪p i, p j⟫ = 0) (he : ∀ a b, ‖p a‖ = ‖p b‖) :
    (∀ i, 11 / 50 < c i ∧ c i ≤ (√3 - 1) / 2) ∧ ∀ i j, i ≠ j → 2 * c i + c j ≤ 1 ∧ c j ≤ c i / (1 - c i) :=
  piercingNumbersOfRightNotLocally _ q _ c ‖p 0‖ S.ten S.coords (fun _ => rfl) S.piercing (S.positive hn) (by simpa only [edge_eq] using hr) (fun i => by rw [edge_eq]; exact he i 0) (not_locally hL)

theorem Chart.six_products (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hn : Positive n) (hr : ∀ i j, i ≠ j → ⟪p i, p j⟫ = 0) (he : ∀ a b, ‖p a‖ = ‖p b‖)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : 0 < ⟪∑ l, q i l • p l - ∑ l, q j l • p l, ∑ l, q i l • p l - p k⟫ := by
  simpa only [far_eq', base_eq] using sixProductsOfRightNotLocally _ ‖p 0‖ S.ten (S.positive hn) (by simpa only [edge_eq] using hr) (fun i => by rw [edge_eq]; exact he i 0) (not_locally hL) i j k hij hjk hik

/-! ## The sum of the piercing numbers is one -/

theorem Chart.heights (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hs : ∑ l, c l = 1) (i : Fin 3) : ⟪p i, ∑ l, c l • p l⟫ = ‖∑ l, c l • p l‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := piercingSumOneGivesEqualHeights (pts p q) q (fun i => ∑ l, q i l - 1) (∑ l, c l • p l) S.outer_normals S.coords (fun _ => rfl) (by simp only [← S.piercing]; exact hs)
    (by simp only [← S.piercing, edge_eq]) (not_locally hL)
  have e : ∀ l : Fin 3, ⟪p l, ∑ l, c l • p l⟫ = ⟪p 0, ∑ l, c l • p l⟫ := by
    have h1' : ⟪p 0, ∑ l, c l • p l⟫ = ⟪p 1, ∑ l, c l • p l⟫ := by simpa only [edge_eq] using (show ⟪![pts p q 0, pts p q 1, pts p q 2] 0 - pts p q 6, _⟫ = ⟪![pts p q 0, pts p q 1, pts p q 2] 1 - pts p q 6, _⟫ from h1)
    have h2' : ⟪p 1, ∑ l, c l • p l⟫ = ⟪p 2, ∑ l, c l • p l⟫ := by simpa only [edge_eq] using (show ⟪![pts p q 0, pts p q 1, pts p q 2] 1 - pts p q 6, _⟫ = ⟪![pts p q 0, pts p q 1, pts p q 2] 2 - pts p q 6, _⟫ from h2)
    intro l; fin_cases l
    exacts [rfl, h1'.symm, (h1'.trans h2').symm]
  rw [← real_inner_self_eq_norm_sq, e i]
  generalize hu : ∑ l, c l • p l = u at e ⊢
  have : ⟪u, u⟫ = ∑ l, c l * ⟪p l, u⟫ := by conv_lhs => rw [← hu, sum_inner]; simp only [real_inner_smul_left, hu]
  rw [this]; simp only [e, ← sum_mul, hs, one_mul]

/-- With a wrong sign, a coordinate is at least `1`. -/
theorem Chart.exists_large_coordinate (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hs : ∑ l, c l = 1) (hw : ∃ i l, i ≠ l ∧ n i l ≤ 0) : ∃ i l, i ≠ l ∧ 1 ≤ q i l := by
  by_contra! h
  obtain ⟨i, l, hil, h1⟩ := hw
  obtain ⟨G, hG, GN⟩ := S.normals
  exact not_locally hL (MinimalityExtra.locallyForPiercingSumOneAndWrongSign _ _ S.ten S.coords h (by simp only [← S.piercing]; exact hs) _ _ hil _ (GN i) (by rw [edge_eq, hG]; exact h1))

/-! ## A large number -/

theorem interior_nonempty (S : Chart p q n c) : (interior (convexHull ℝ (tipAndTwoTriangles p q : Set ℝ³))).Nonempty := by
  refine MirrorSection.interior_nonempty_of_det (show (0 : ℝ³) ∈ _ from ?_) (show p 0 ∈ _ from ?_) (show p 1 ∈ _ from ?_) (show p 2 ∈ _ from ?_) (by simpa using S.det) <;> simp [tipAndTwoTriangles]

theorem Chart.not_through_base (S : Chart p q n c) (hR : ¬ IsRupert (tipAndTwoTriangles p q)) : DoesNotGoThroughItsBase p q := by
  intro a b d ha f hf h1 ν e h2 h3 h4 h5 h6 e₀ E h7
  by_contra! h
  have V : insert (0 : ℝ³) (univ.image p ∪ univ.image fun i => ∑ j, q i j • p j) = tipAndTwoTriangles p q := by
    have : univ.image p = {p 0, p 1, p 2} := by rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide]; simp only [image_insert, image_singleton]
    rw [this]; exact (insert_union _ _ _).symm
  refine hR (V ▸ cappedOctahedronGoesThroughItsBase 0 p (fun i => ∑ j, q i j • p j) q (fun i => by simp only [sub_zero]) ?_ a b d (fun i => ⟨(S.faces.1 i a).le, ha i⟩) f hf h1 ν e h2 ?_ ?_ h5 h6 e₀ E ?_ ?_)
  · rw [V]; exact interior_nonempty S
  · rwa [sub_zero]
  · rwa [sub_zero]
  · rwa [V]
  · rwa [sub_zero]

theorem Chart.with_wrong_sign (S : Chart p q n c) (T : RemainingSolid p q n c) (hR : ¬ IsRupert (tipAndTwoTriangles p q)) (hw : ∃ i l, i ≠ l ∧ n i l ≤ 0) :
    RemainingSolidWithWrongSign p q n c :=
  { T with
    wrong := hw
    rules := shapeRulesForATipAndTwoTriangles p q n c S.independent S.faces T.not_locally
    not_through_base := S.not_through_base hR }

/-- The labels of `p i` and `A i`. -/
def nb (i : Fin 3) : Fin 7 := ![0, 1, 2] i
def op (i : Fin 3) : Fin 7 := ![3, 4, 5] i

theorem pts_nb (i : Fin 3) : pts p q (nb i) = p i := by fin_cases i <;> rfl
theorem pts_op (i : Fin 3) : pts p q (op i) = ∑ m, q i m • p m := by fin_cases i <;> rfl

/-- The solid from the common point of the three planes. -/
theorem Chart.six (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hs : ∑ l, c l < 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∃ P : Fin 3 → ℝ³, LinearIndependent ℝ P ∧ ¬ IsLocallyRupert (univ.image ![P 0, P 1, P 2, coef q c i j • P 1 + coef q c i k • P 2, coef q c j i • P 0 + coef q c j k • P 2,
      coef q c k i • P 0 + coef q c k j • P 1, c i • P 0 + c j • P 1 + c k • P 2]) := by
  have s0 := sub_pos.2 hs
  obtain ⟨C, hC⟩ : ∃ C, C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m := ⟨_, rfl⟩
  have hT : c i • (p i + C) + c j • (p j + C) + c k • (p k + C) = C + 0 := by
    have e1 : ∑ m, c m • p m = (1 - ∑ m, c m) • C := by rw [hC, smul_inv_smul₀ s0.ne']
    have e2 : ∑ m, c m • p m = c i • p i + c j • p j + c k • p k := LargeEntry.sum_vec hij hjk hik _
    have e3 := ordered hij hjk hik c
    rw [e2, e3] at e1
    have e4 : c i • (p i + C) + c j • (p j + C) + c k • (p k + C) = (c i • p i + c j • p j + c k • p k) + (c i + c j + c k) • C := by module
    rw [e4, e1]; module
  have A := fun {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) => SixVertices.chart (P := fun l => p l + C) S.shape hs hC (fun _ => rfl) hij hjk hik
  have ind : LinearIndependent ℝ ![p i, p j, p k] := by
    have inj : Function.Injective ![i, j, k] := by clear * - hij hjk hik; revert i j k; decide
    convert S.independent.comp _ inj using 1
    ext1 l; fin_cases l <;> rfl
  refine ⟨![p i + C, p j + C, p k + C], ?_, fun h => hL (isLocallyRupert_of_isLocallyRupert_image_add C _ ?_)⟩
  · rw [Fintype.linearIndependent_iff] at ind ⊢
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val] at hg
    have e2 : ∑ m, c m • p m = c i • p i + c j • p j + c k • p k := LargeEntry.sum_vec hij hjk hik _
    have e3 := ordered hij hjk hik c
    obtain ⟨s, hs'⟩ : ∃ s, s = (1 - ∑ m, c m)⁻¹ := ⟨_, rfl⟩
    have es : s * (1 - (c i + c j + c k)) = 1 := by rw [hs', ← e3, inv_mul_cancel₀ s0.ne']
    rw [hC, ← hs', e2] at hg
    have k := ind (fun l => g l + (g 0 + g 1 + g 2) * (s * ![c i, c j, c k] l)) (by
      simp only [Fin.sum_univ_three, Matrix.cons_val]
      rw [← hg]; module)
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    simp only [Matrix.cons_val] at k0 k1 k2
    have z : (g 0 + g 1 + g 2) * s = 0 := by linear_combination k0 + k1 + k2 + (g 0 + g 1 + g 2) * es
    intro l
    have := k l
    rw [← mul_assoc, z, zero_mul, add_zero] at this; exact this
  · have a0 := A hij hjk hik
    have a1 := A hij.symm hik hjk
    have a2 := A hik.symm hij hjk.symm
    beta_reduce at a0 a1 a2
    let σ : Fin 7 → Fin 7 := ![nb i, nb j, nb k, op i, op j, op k, 6]
    have hσ : Function.Surjective σ := by clear * - hij hjk hik; revert i j k; decide
    have e : (fun m => C + pts p q (σ m)) = ![p i + C, p j + C, p k + C, coef q c i j • (p j + C) + coef q c i k • (p k + C), coef q c j i • (p i + C) + coef q c j k • (p k + C),
        coef q c k i • (p i + C) + coef q c k j • (p j + C), c i • (p i + C) + c j • (p j + C) + c k • (p k + C)] := by
      rw [hT, ← a0, ← a1, ← a2]
      ext1 m
      fin_cases m
      exacts [(congrArg (C + ·) (pts_nb i)).trans (add_comm _ _), (congrArg (C + ·) (pts_nb j)).trans (add_comm _ _), (congrArg (C + ·) (pts_nb k)).trans (add_comm _ _),
        (congrArg (C + ·) (pts_op i)).trans (add_comm _ _), (congrArg (C + ·) (pts_op j)).trans (add_comm _ _), (congrArg (C + ·) (pts_op k)).trans (add_comm _ _), rfl]
    have e' : (tipAndTwoTriangles p q).image (fun y => C + y) = univ.image fun m => C + pts p q (σ m) := by
      rw [← image_pts, image_image]
      ext y
      simp only [mem_image, mem_univ, true_and, Function.comp]
      exact ⟨fun ⟨l, hl⟩ => (hσ l).imp fun m hm => by rw [hm]; exact hl, fun ⟨m, hm⟩ => ⟨σ m, hm⟩⟩
    rw [e', e]; exact h

/-! ## Several large entries -/

theorem Chart.large (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hs : ∑ l, c l < 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (e1 : entry q c j i < 1) (e2 : entry q c k i < 1) (e3 : entry q c k j < 1) (h : 1 ≤ entry q c i k ∨ 1 ≤ entry q c j k) (e4 : 1 ≤ entry q c i j) :
    c j * (entry q c j k - entry q c i k * (1 - entry q c j i)) ≤ entry q c i j * (1 - entry q c j i) * (1 - c i - c k) ∧
      (1 ≤ entry q c j k → entry q c i k < 1 → entry q c i j * (1 - entry q c k i) + entry q c i k * entry q c k j < entry q c k j) ∧
      (1 ≤ entry q c j k → 1 ≤ entry q c i k → entry q c k j * (entry q c j i + entry q c j k - entry q c i k) < entry q c i j * (1 - entry q c k i)) := by
  obtain ⟨P, hP, hN⟩ := S.six hL hs hij hjk hik
  have H := S.shape
  have cl := closed H hs hij hjk hik
  have s' := hs
  rw [ordered hij hjk hik] at s'
  have c1 := H.c_pos i
  have c2 := H.c_pos j
  have c3 := H.c_pos k
  have pos := fun {i l : Fin 3} (h : i ≠ l) => coef_pos H h
  have one := fun {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) => (sub_pos.1 ((coef_sum H hij hjk hik).symm ▸ mul_pos (sub_pos.2 hs) (R_pos H i)) : 1 < coef q c i j + coef q c i k)
  simp only [entry_eq] at *
  rcases lt_or_ge (coef q c i k) 1 with u | u <;> rcases lt_or_ge (coef q c j k) 1 with v | v
  · exact absurd h (by simp only [not_or, not_le]; exact ⟨u, v⟩)
  · have K := sixTipChainEightOrLocally P _ _ _ _ _ _ _ _ _ hP e4 v (pos hik) u (pos hij.symm) e1 (pos hik.symm) e2 (pos hjk.symm) e3 cl c1 c2 c3 s' hN
    exact ⟨K.2.1, fun _ _ => K.1, fun _ h => absurd h u.not_ge⟩
  · have K := sixTipLargeRowTenOrLocally P _ _ _ _ _ _ _ _ _ hP e4 u e1 v e2 e3 (one hij.symm hik hjk) (one hik.symm hij hjk.symm) cl c1 c2 c3 s' hN
    exact ⟨K.1, fun h _ => absurd h v.not_ge, fun h _ => absurd h v.not_ge⟩
  · have K := sixTipThreeLargeFiveOrLocally P _ _ _ _ _ _ _ _ _ hP e4 u v (pos hij.symm) e1 (pos hik.symm) e2 (pos hjk.symm) e3 cl c1 c2 c3 s' hN
    exact ⟨K.2.1, fun _ h => absurd h u.not_gt, fun _ _ => K.1⟩

/-! ## One wrong sign -/

theorem Chart.one_wrong_sign (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) (hq : ∀ i l, i ≠ l → q i l < 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h1 : n i j ≤ 0) (h2 : ∀ l m, l ≠ m → (l, m) ≠ (i, j) → 0 < n l m) {h : Fin 3 → ℝ} (hh : ∀ l, h l < 1 ∧ ∑ m, h m * q l m = 1) :
    FactsForOneWrongSign p (fun l => ∑ m, q l m • p m) q n h i j k := by
  obtain ⟨G, hG, GN⟩ := S.normals
  obtain ⟨H, hH⟩ := exists_vector S.independent h
  have top := S.top hh hH
  have N := not_locally hL
  have E : ∀ l, p l = ![pts p q 0, pts p q 1, pts p q 2] l - pts p q 6 := fun l => (edge_eq l).symm
  have sik : 0 < n i k := h2 i k hik (by simp [hjk.symm])
  have sji : 0 < n j i := h2 j i hij.symm (by simp [hij.symm])
  have sjk : 0 < n j k := h2 j k hjk (by simp [hij.symm])
  have ski : 0 < n k i := h2 k i hik.symm (by simp [hik.symm])
  have skj : 0 < n k j := h2 k j hjk.symm (by simp [hik.symm])
  have gj : ⟪G i, p j⟫ ≤ 0 := (hG i j).trans_le h1
  have g1 : ∀ l, ⟪G l, ![pts p q 0, pts p q 1, pts p q 2] l - pts p q 6⟫ = 1 := fun l => by rw [edge_eq, hG, S.shape.one]
  refine ⟨fun near => ?_, fun near => ?_, fun near => ?_, fun near => ?_, fun far hc => ?_⟩
  · by_contra! k1
    refine N (oneWrongSignBelowTheCap _ q S.ten S.coords hq k j i hjk.symm hij.symm hik.symm G GN H top p E ?_ ?_ ?_ ?_ ?_ gj ?_ ?_) <;> try rw [hG]; assumption
    · rw [inner_sub_right, hH, hH]; exact sub_nonpos.2 near
    · rw [far_eq, far_eq]; exact k1
  · by_contra! k1
    refine N (oneSignWithTwoNonpositiveProductsLocally _ q S.ten S.coords hq k j i hjk.symm hij.symm hik.symm G GN H top p E ?_ ?_ ?_ ?_ ?_ gj ?_ fun _ => ?_) <;> try rw [hG]; assumption
    · rw [inner_sub_right, hH, hH]; exact sub_nonpos.2 near
    · rw [far_eq, far_eq, far_eq]; exact k1
  · by_contra! k1
    refine N (oneWrongSignNearSideOfCapLocally _ q S.ten S.coords hq G GN g1 i j k hij hjk hik H ?_ ?_ ?_ ?_ ?_ ?_ top ?_ k1) <;> simp only [edge_eq, hG, hH] <;> assumption
  · by_contra! k1
    refine N (oneWrongSignOnNearSideLocally _ q S.ten S.coords hq G GN g1 i j k hij hjk hik H ?_ ?_ ?_ ?_ ?_ ?_ top ?_) <;> simp only [edge_eq, hG, hH]
    exacts [lt_of_le_of_ne h1 k1, sik, sji, sjk, ski, skj, near]
  · by_contra! k1
    refine N (locallyRupertForTwoViewsWithOneWrongSign _ q S.ten S.coords hq i j k hij hjk hik (G i) (G j) (G k) H (GN i) (GN j) (GN k) top (by rw [edge_eq, hG]; exact h1) (by rw [edge_eq, hG]; exact sji.le)
      (by rw [edge_eq, hG]; exact sjk.le) (by rw [edge_eq, hG]; exact ski.le) (by rw [edge_eq, hG]; exact skj.le) ?_ hc ?_ ?_)
    · rw [base_eq, base_eq, inner_sub_right, hH, hH]; exact sub_nonpos.2 far
    · rw [far_eq', far_eq', base_eq, base_eq]; exact k1.1
    · rw [far_eq', far_eq', base_eq, base_eq]; exact k1.2

end MinimalityExtra.CappedOctahedronCases

end
