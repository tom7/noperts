module

public import MinimalityExtra.TenOpenCases.NormalForm

/-!
# The normal form: consequences, and the right-angled point behind the tip

If all products `n i l` are positive and the solid is not locally Rupert, then there is a point `O` with right angles behind the tip or at the tip (`RightAngledPoint`). The six other vertices and `O`
span the comparison solid. If the solid is not Rupert, then we know more about the three lengths at `O` and the coordinates (`LengthsOfANopert`).
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.CappedOctahedronCases

open MinimalityExtra
open MinimalityExtra.TipPiercing (pts image_pts Shape Coordinates Solid)

variable {p : Fin 3 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ}

theorem Chart.shape (S : Chart p q n c) : Shape q n c := LargeCoordinates.shape_of S.faces

/-- All products of the edges at the tip with the outer normals of the faces `B i`, `A j`, `A k` are positive. This is the case of the Septopert, and here a local passage is not enough for every solid. -/
def Positive (n : Fin 3 → Fin 3 → ℝ) : Prop := ∀ i l, i ≠ l → 0 < n i l

theorem Chart.outer_normals (S : Chart p q n c) : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal (pts p q) s m := by
  obtain ⟨t, f, g, H, -, -⟩ := S.shape.solid (det3_same _ _ _ ▸ S.det)
  intro s hs
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, H.t0⟩, ⟨_, H.t1⟩, ⟨_, H.t2⟩, ⟨_, H.f0⟩, ⟨_, H.f1⟩, ⟨_, H.f2⟩, ⟨_, H.g0⟩, ⟨_, H.g1⟩, ⟨_, H.g2⟩]

theorem Chart.coordinates : Coordinates (pts p q) q := by
  intro i
  fin_cases i <;> simp [pts, Fin.sum_univ_three]

theorem R_pos (S : Shape q n c) (i : Fin 3) : 0 < ∑ j, q i j - 1 := LargeCoordinates.Shape.R_pos S i

/-- The numbers `n i l` belong to every outer normal of the face. -/
theorem Chart.positive_of_level (S : Chart p q n c) (hn : Positive n) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {a : Fin 3 → ℝ} {l : ℝ} (hl : 0 < l)
    (h0 : a i = l) (h1 : ∑ m, q j m * a m = l) (h2 : ∑ m, q k m * a m = l) : ∀ m, 0 < a m := by
  have H := S.shape
  have e : ∀ v : Fin 3 → ℝ, ∑ m, v m = v i + v j + v k := fun v => by
    rw [Fin.sum_univ_three]; revert hij hjk hik
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> ring
  have f1 := (H.face i j hij).2
  have f2 := (H.face i k hik).2
  rw [e] at h1 h2 f1 f2
  rw [H.one] at f1 f2
  have dj := H.diag j
  have dk := H.diag k
  have oj := H.off j k hjk
  have ok := H.off k j hjk.symm
  have D : 0 < q j k * q k j - q j j * q k k := by
    have := mul_lt_mul'' oj ok (mul_nonneg (H.c_pos j).le (R_pos H k).le) (mul_nonneg (H.c_pos k).le (R_pos H j).le)
    rw [← dj, ← dk]; linarith
  have ej : a j = l * n i j := by
    refine mul_left_cancel₀ D.ne' ?_
    subst h0; linear_combination q j k * (h2 - a i * f2) - q k k * (h1 - a i * f1)
  have ek : a k = l * n i k := by
    refine mul_left_cancel₀ D.ne' ?_
    subst h0; linear_combination q k j * (h1 - a i * f1) - q j j * (h2 - a i * f2)
  intro m
  have : m = i ∨ m = j ∨ m = k := by clear * - hij hjk hik; revert i j k m; decide
  rcases this with rfl | rfl | rfl
  · rw [h0]; exact hl
  · rw [ej]; exact mul_pos hl (hn _ _ hij)
  · rw [ek]; exact mul_pos hl (hn _ _ hik)

theorem Chart.positive (S : Chart p q n c) (hn : Positive n) : ∀ s ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal (pts p q) s m →
    ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, pts p q i - pts p q 6⟫ := by
  have k : ∀ (m : ℝ³) i, ⟪m, ∑ j, q i j • p j⟫ = ∑ j, q i j * ⟪m, p j⟫ := fun m i => by simp only [inner_sum, real_inner_smul_right]
  intro s hs m hm
  have fin : (∀ l, 0 < ⟪m, p l⟫) → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, pts p q i - pts p q 6⟫ := fun h i hi => by
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · change 0 < ⟪m, p 0 - 0⟫; rw [sub_zero]; exact h 0
    · change 0 < ⟪m, p 1 - 0⟫; rw [sub_zero]; exact h 1
    · change 0 < ⟪m, p 2 - 0⟫; rw [sub_zero]; exact h 2
  have z : ⟪m, pts p q 6⟫ = 0 := inner_zero_right m
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · have h0 := (hm 0 (by decide) 6).2 (by decide)
    exact fin (S.positive_of_level hn (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (z ▸ h0) rfl ((k m 1).symm.trans ((hm 0 (by decide) 4).1 (by decide))) ((k m 2).symm.trans ((hm 0 (by decide) 5).1 (by decide))))
  · have h0 := (hm 1 (by decide) 6).2 (by decide)
    exact fin (S.positive_of_level hn (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide) (z ▸ h0) rfl ((k m 0).symm.trans ((hm 1 (by decide) 3).1 (by decide))) ((k m 2).symm.trans ((hm 1 (by decide) 5).1 (by decide))))
  · have h0 := (hm 2 (by decide) 6).2 (by decide)
    exact fin (S.positive_of_level hn (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide) (z ▸ h0) rfl ((k m 0).symm.trans ((hm 2 (by decide) 3).1 (by decide))) ((k m 1).symm.trans ((hm 2 (by decide) 4).1 (by decide))))

/-- The three strips at the tip: the sum of the piercing numbers is at most `1`. -/
theorem Chart.sum_le (S : Chart p q n c) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) : ∑ l, c l ≤ 1 := by
  by_contra! h
  refine hL (image_pts p q ▸ threeStripsAtTheTipLocally (pts p q) q (fun i => ∑ j, q i j - 1) (fun s hs => S.outer_normals s (by simp only [mem_insert, mem_singleton] at hs ⊢; tauto)) Chart.coordinates (fun _ => rfl) ?_)
  have : ∀ i, q i i / (∑ j, q i j - 1) = c i := fun i => by rw [← S.shape.diag i, mul_div_cancel_right₀ _ (R_pos S.shape i).ne']
  simpa only [this] using h

/-! ## The right-angled point -/

/-- **The right-angled point behind the tip.** The point is `O = -∑ m, t m • P m`, the edges from `O` to the three neighbors `p l` of the tip are the vectors `P l`, and they are perpendicular. From `O`, the tip has the coordinates `t`, and `A i` has the coordinates `coordinateFromRightAngles q t i`.
The tip and `O` are on the same side of the plane of `p 0`, `p 1`, `p 2`. The case `t = 0` is a right-angled tip. The inequalities are those of `BoundsForAnArbitraryTipFromTheRightAngledTip`. -/
structure RightAngledPoint (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (P : Fin 3 → ℝ³) (t : Fin 3 → ℝ) : Prop where
  right : ∀ i j, i ≠ j → ⟪P i, P j⟫ = 0
  edge : ∀ l, p l = P l - ∑ m, t m • P m
  side : ∑ l, t l < 1
  coordinates_pos : ∀ i, 0 < ∑ l, coordinateFromRightAngles q t i l - 1 ∧ ∀ l, 0 < coordinateFromRightAngles q t i l
  piercing : ∑ i, coordinateFromRightAngles q t i i / (∑ l, coordinateFromRightAngles q t i l - 1) ≤ 1
  view : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ‖P i‖ ^ 2 * (coordinateFromRightAngles q t i i / (∑ l, coordinateFromRightAngles q t i l - 1)) ≤ ‖P k‖ ^ 2 * (1 - coordinateFromRightAngles q t i i / (∑ l, coordinateFromRightAngles q t i l - 1) - coordinateFromRightAngles q t j j / (∑ l, coordinateFromRightAngles q t j l - 1))
  angle : ∀ i j, i ≠ j → ∑ l, ‖P l‖ ^ 2 * t l ^ 2 ≤ ‖P i‖ ^ 2 * t i + ‖P j‖ ^ 2 * t j
  one_negative : t ≠ 0 → ∀ i j, i ≠ j → 0 < t i ∨ 0 < t j

/-- **What we know about the lengths and the coordinates at the right-angled point, if the solid is not Rupert.** These are conclusions from passages that are not close to the trivial one. -/
structure LengthsOfANopert (q : Fin 3 → Fin 3 → ℝ) (P : Fin 3 → ℝ³) (t : Fin 3 → ℝ) : Prop where
  bounds : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 ≤ t k →
    (0 ≤ t j → ‖P i‖ < (2 + √2) * max ‖P j‖ ‖P k‖) ∧ (‖P k‖ ≤ ‖P j‖ → 0 ≤ t i → (√2 - 1) / 2 * ‖P k‖ < ‖P i‖) ∧
      (‖P k‖ ≤ ‖P j‖ → t i ≤ 0 → ∀ M, 1 ≤ M → (∀ n, coordinateFromRightAngles q t n i ≤ M) → (√2 - 1) / 2 * ‖P k‖ < ‖P i‖ * (M - t i))
  noExchange : (∀ l, 0 ≤ t l) → ¬ ExchangeOfAxesApplies (fun l => ‖P l‖) (coordinateFromRightAngles q t)
  noCycle : (∀ l, 0 ≤ t l) → coordinateFromRightAngles q t 0 1 = coordinateFromRightAngles q t 1 2 → coordinateFromRightAngles q t 1 2 = coordinateFromRightAngles q t 2 0 → coordinateFromRightAngles q t 1 0 = coordinateFromRightAngles q t 2 1 → coordinateFromRightAngles q t 2 1 = coordinateFromRightAngles q t 0 2 → ∀ a b, ‖P a‖ = ‖P b‖

theorem sum_pts {P : Fin 3 → ℝ³} {t : Fin 3 → ℝ} {O : ℝ³} (hO : O = -∑ m, t m • P m) (he : ∀ l, p l = P l + O) (i : Fin 3) : ∑ j, q i j • p j - O = ∑ l, coordinateFromRightAngles q t i l • P l := by
  simp only [he, coordinateFromRightAngles]
  rw [hO]
  simp only [Fin.sum_univ_three]
  module

/-- **The right-angled point exists**, if all products are positive and the solid is not locally Rupert. If it is not even Rupert, we know more. -/
theorem Chart.exists_point (S : Chart p q n c) (hn : Positive n) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) :
    ∃ P t, RightAngledPoint p q P t ∧ (¬ IsRupert (tipAndTwoTriangles p q) → LengthsOfANopert q P t) := by
  have hL' : ¬ IsLocallyRupert (univ.image (pts p q)) := by rwa [image_pts]
  obtain ⟨O, t, -, hr, ht, hs, -⟩ := rightAngledTipForNotLocallyExists (pts p q) S.outer_normals (S.positive hn) hL'
  have eP : (fun l => ![pts p q 0, pts p q 1, pts p q 2] l - O) = fun l => p l - O := by ext1 l; fin_cases l <;> rfl
  have eP' := congrFun eP
  have hO : O = -∑ m, t m • (p m - O) := by
    have : (0 : ℝ³) - O = ∑ m, t m • (p m - O) := by simp only [← eP']; exact ht
    rw [← this]; simp
  have hA : ∀ i, ![pts p q 3, pts p q 4, pts p q 5] i - O = ∑ l, coordinateFromRightAngles q t i l • (![pts p q 0, pts p q 1, pts p q 2] l - O) := fun i => by
    simp only [eP']
    rw [← sum_pts (p := p) hO fun l => (sub_add_cancel _ _).symm]
    fin_cases i <;> rfl
  obtain ⟨b1, ⟨b2, b3⟩, b4, -⟩ := boundsForArbitraryTipFromRightAngledTip (pts p q) O t (coordinateFromRightAngles q t) _ _ S.outer_normals (S.positive hn) hL' hr ht hs hA (fun _ => rfl) (fun _ => rfl)
  have hr' := hr
  simp only [eP'] at b3 b4 hr
  have h6 : t ≠ 0 → pts p q 6 ≠ O := fun h0 h => h0 (by
    change (0 : ℝ³) = O at h
    have k : ∀ l, p l - O = p l := fun l => by rw [← h, sub_zero]
    simp only [k] at hO
    rw [← h, eq_comm, neg_eq_zero] at hO
    exact funext fun l => Fintype.linearIndependent_iff.1 S.independent t hO l)
  refine ⟨fun l => p l - O, t, ⟨hr, fun l => ?_, hs, b1, b2, b3, fun i j h => (b4 i j h).1, fun h0 i j h => (b4 i j h).2 (h6 h0)⟩, fun hR => ?_⟩
  · rw [← neg_eq_iff_eq_neg.2 hO]; abel
  have hR' : ¬ IsRupert (univ.image (pts p q)) := by rwa [image_pts]
  have LB := lengthsForAnArbitraryTipOfANopert (pts p q) O t (coordinateFromRightAngles q t) _ S.outer_normals (S.positive hn) hR' hr' ht hs hA (fun _ => rfl)
  simp only [eP'] at LB
  -- the comparison solid with the tip `O`
  have hA' : ∀ i, ∑ j, q i j • p j - O = ∑ l, coordinateFromRightAngles q t i l • (p l - O) := sum_pts hO fun l => (sub_add_cancel _ _).symm
  have hy : pts (fun l => p l - O) (coordinateFromRightAngles q t) = fun i => Function.update (pts p q) 6 O i - O := by
    ext1 i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact (hA' 0).symm
    · exact (hA' 1).symm
    · exact (hA' 2).symm
    · exact (sub_self O).symm
  have move : ∀ {s m}, IsOuterNormal (Function.update (pts p q) 6 O) s m → IsOuterNormal (pts (fun l => p l - O) (coordinateFromRightAngles q t)) s m := fun {s m} h i hi j => by
    simp only [hy, inner_sub_right]
    exact ⟨fun hj => by rw [(h i hi j).1 hj], fun hj => sub_lt_sub_right ((h i hi j).2 hj) _⟩
  have back : ∀ {s m}, IsOuterNormal (pts (fun l => p l - O) (coordinateFromRightAngles q t)) s m → IsOuterNormal (Function.update (pts p q) 6 O) s m := fun {s m} h i hi j => by
    have k := h i hi j
    simp only [hy, inner_sub_right] at k
    exact ⟨fun hj => sub_left_injective (k.1 hj), fun hj => (sub_lt_sub_iff_right _).1 (k.2 hj)⟩
  obtain ⟨F1, F2, F3⟩ := solidWithRightAngledTipHasSameFaces (pts p q) O t S.outer_normals (S.positive hn) hL' hr' ht hs
  have G1 : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal (pts (fun l => p l - O) (coordinateFromRightAngles q t)) s m := by
    intro s hs'
    by_cases h : s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}} : Finset (Finset (Fin 7)))
    · obtain ⟨m, hm⟩ := F1 s h; exact ⟨m, move hm⟩
    · obtain ⟨m, hm⟩ := S.outer_normals s hs'
      exact ⟨m, move (F2 s (by simp only [mem_insert, mem_singleton] at hs' h ⊢; tauto) m hm)⟩
  have G2 : (∀ l, 0 ≤ t l) → ∀ s ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal (pts (fun l => p l - O) (coordinateFromRightAngles q t)) s m →
      ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, pts (fun l => p l - O) (coordinateFromRightAngles q t) i - pts (fun l => p l - O) (coordinateFromRightAngles q t) 6⟫ := fun h0 s hs' m hm i hi => by
    have := F3 h0 s hs' m (back hm) i hi
    have e6 : pts (fun l => p l - O) (coordinateFromRightAngles q t) 6 = 0 := rfl
    rw [e6, sub_zero, hy]
    beta_reduce
    rwa [Function.update_of_ne (by rintro rfl; revert hi; decide)]
  have L0 : ∀ l, 0 < ‖p l - O‖ := by
    have k : ∀ {s : Finset (Fin 7)} (l : Fin 7), s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}} : Finset (Finset (Fin 7))) → 6 ∈ s → l ∉ s → l ≠ 6 → 0 < ‖pts p q l - O‖ := fun {s} l h h6 hl hl6 => by
      obtain ⟨m, hm⟩ := F1 s h
      have := (hm 6 h6 l).2 hl
      rw [Function.update_self, Function.update_of_ne hl6] at this
      exact norm_pos_iff.2 (sub_ne_zero.2 fun e => this.ne (by rw [e]))
    intro l
    fin_cases l
    exacts [k (s := {1, 2, 6}) 0 (by decide) (by decide) (by decide) (by decide), k (s := {0, 2, 6}) 1 (by decide) (by decide) (by decide) (by decide), k (s := {0, 1, 6}) 2 (by decide) (by decide) (by decide) (by decide)]
  have M : ∀ a b, ⟪p a - O, p b - O⟫ = if a = b then ‖p a - O‖ ^ 2 else 0 := fun a b => by
    split_ifs with h
    · rw [h, real_inner_self_eq_norm_sq]
    · exact hr a b h
  have fin : IsRupert ({∑ l, t l • (p l - O), p 0 - O, p 1 - O, p 2 - O} ∪ univ.image fun l => ∑ m, coordinateFromRightAngles q t l m • (p m - O)) → False := fun h => hR (by
    refine Minimality.isRupert_of_isRupert_image_add (-O) _ ?_
    convert h using 1
    rw [tipAndTwoTriangles, image_union, image_image]
    congr 1
    · have : ∑ l, t l • (p l - O) = -O + 0 := by rw [← neg_eq_iff_eq_neg.2 hO, add_zero]
      rw [this]
      simp only [image_insert, image_singleton, neg_add_eq_sub]
    · exact image_congr fun i _ => (neg_add_eq_sub _ _).trans (hA' i))
  refine ⟨LB, fun h0 ⟨π, i, j, k, hij, hjk, hik, l1, l2, l3, h⟩ => ?_, fun h0 a1 a2 a3 a4 a b => ?_⟩
  · exact fin (rightAngledSolidRupertByExchangeOfAxes _ _ (fun l => ‖p l - O‖) π i j k hij hjk hik L0 M _ rfl G1 (G2 h0) l1 l2 l3 h t h0 hs.le)
  · by_contra h
    exact fin (rightSolidWithCyclicCoordinatesRupert _ _ (fun l => ‖p l - O‖) L0 M _ rfl G1 (G2 h0) a1 a2 a3 a4 ⟨a, b, h⟩ t h0 hs.le)

end MinimalityExtra.CappedOctahedronCases

end
