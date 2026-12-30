module

public import MinimalityExtra
public import MinimalityExtra.LowerTipTests
public import MinimalityExtra.ExchangedAxes
public import MinimalityExtra.TriangularShadow
public import MinimalityExtra.OffAxisTip
public import Rupert.Similarity
public import MinimalityExtra.TwistedTriangles
public import MinimalityExtra.TipPiercing
public import MinimalityExtra.RightAngledSolidTwoBumps

/-!
# Right-angled solids: cycles of arrows, cyclic coordinates, and what failure of two bumps implies

* `rightAngledSolidWithACycleOfArrowsIsLocallyRupert`
* `rightAngledSolidWithEqualRowSumsAndCyclicLargerEntriesIsLocallyRupert`
* `rightAngledSolidWithPiercingSumAboveOneIsLocallyRupert`
* `rightAngledSolidWithEqualLengthsAndChiralCoordinatesIsLocallyRupert`
* `rightAngledSolidWithCyclicCoordinatesOutsideTheFamilyIsRupert`
* `rightAngledSolidWithCyclicCoordinatesThatIsNotRupertIsInTheSymmetricFamily`
* `equalLengthSolidThatIsNotRupertHasNestedRows`
* `rightAngledSolidInABoxWithSimilarRowGapsIsRupert`
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Minimality Filter

namespace CyclicArrows

open MinimalityExtra

theorem _root_.MinimalityExtra.rightAngledSolidWithACycleOfArrowsIsLocallyRupert : RightAngledSolidWithACycleOfArrowsIsLocallyRupert := by
  intro p q b c H t S σ hp hq hH ho t0 ts hS hσ har
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image (fun l => t l * ‖p l‖ ^ 2) hS
  obtain ⟨i, r, hij, hjk, hik, r0, r1, hc, hqj, hbb, hz, halt⟩ := har j hj
  refine edgeDifferenceBelowRightAnglesIsLocallyRupert p q b c H t i j (σ j) r hp hq hH ho t0 ts hij hjk hik r0 r1 hc hqj hbb hz halt ?_
  have h1 : 0 ≤ t (σ j) * ‖p (σ j)‖ ^ 2 := mul_nonneg (t0 _) (sq_nonneg _)
  exact (mul_le_of_le_one_left h1 r1).trans (hmax _ (hσ j hj))

/-- A number `r` just below `1` satisfies the strict conditions of an arrow. -/
theorem exists_factor (c β γ z₁ z₂ w₁ w₂ : ℝ) (h1 : γ < β) (h2 : z₁ < z₂) (h3 : w₁ < w₂) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ c * (1 - r) < 1 ∧ r * γ < β ∧ z₁ < r * z₂ ∧ w₁ < r * w₂ := by
  have ev : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → f 1 < g 1 → ∀ᶠ r in 𝓝[<] (1 : ℝ), f r < g r :=
    fun f g hf hg h => nhdsWithin_le_nhds (hf.continuousAt.eventually_lt hg.continuousAt h)
  have a := ev (fun _ => 0) (fun r => r) continuous_const continuous_id (by norm_num)
  have b : ∀ᶠ r in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
  have c' := ev (fun r => c * (1 - r)) (fun _ => 1) (by fun_prop) continuous_const (by norm_num)
  have d := ev (fun r => r * γ) (fun _ => β) (by fun_prop) continuous_const (by simpa using h1)
  have e := ev (fun _ => z₁) (fun r => r * z₂) continuous_const (by fun_prop) (by simpa using h2)
  have f := ev (fun _ => w₁) (fun r => r * w₂) continuous_const (by fun_prop) (by simpa using h3)
  exact (a.and (b.and (c'.and (d.and (e.and f))))).exists

/-- The normal of the face with `p i`, `A j`, `A k`, if the row sums are equal and larger than `1`, the diagonal is `z`, and the other entries are larger than `z`. -/
theorem normal_row (q : Fin 3 → Fin 3 → ℝ) (z s : ℝ) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (z0 : 0 < z) (s1 : 1 < s) (hd : ∀ a, q a a = z)
    (hs : ∀ a, ∑ m, q a m = s) (hz : ∀ a b, a ≠ b → z < q a b) :
    ∃ β : Fin 3 → ℝ, β i = 1 ∧ β j < 1 ∧ β k < 1 ∧ ∑ m, β m * q j m = 1 ∧ ∑ m, β m * q k m = 1 ∧ ∑ m, β m * q i m < 1 ∧ (q k i < q j i → β k < β j) := by
  have a1 := hz i j hij
  have a2 := hz i k hik
  have a3 := hz j i hij.symm
  have a4 := hz j k hjk
  have a5 := hz k i hik.symm
  have a6 := hz k j hjk.symm
  have si : q i i + q i j + q i k = s := by rw [← TwoBumps.sum3 _ hij hjk hik]; exact hs i
  have sj : q j i + q j j + q j k = s := by rw [← TwoBumps.sum3 _ hij hjk hik]; exact hs j
  have sk : q k i + q k j + q k k = s := by rw [← TwoBumps.sum3 _ hij hjk hik]; exact hs k
  rw [hd] at si sj sk
  have D0 : 0 < q j k * q k j - z ^ 2 := by nlinarith [mul_lt_mul'' a4 a6 z0.le z0.le]
  obtain ⟨B, hB⟩ : ∃ B, B = (q j k * (1 - q k i) - z * (1 - q j i)) / (q j k * q k j - z ^ 2) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (q k j * (1 - q j i) - z * (1 - q k i)) / (q j k * q k j - z ^ 2) := ⟨_, rfl⟩
  have Dn : q j k * q k j - z ^ 2 ≠ 0 := D0.ne'
  have hB' : B * (q j k * q k j - z ^ 2) = q j k * (1 - q k i) - z * (1 - q j i) := by rw [hB, div_mul_cancel₀ _ Dn]
  have hG' : G * (q j k * q k j - z ^ 2) = q k j * (1 - q j i) - z * (1 - q k i) := by rw [hG, div_mul_cancel₀ _ Dn]
  have e1 : q j i + z * B + q j k * G = 1 := mul_right_cancel₀ Dn (by linear_combination z * hB' + q j k * hG')
  have e2 : q k i + q k j * B + z * G = 1 := mul_right_cancel₀ Dn (by linear_combination q k j * hB' + z * hG')
  have B1 : B < 1 := by
    rw [hB, div_lt_one D0]
    have : q j k * (1 - q k i) - z * (1 - q j i) - (q j k * q k j - z ^ 2) = (1 - s) * (q j k - z) := by
      have h1 : q k i = s - z - q k j := by linarith
      have h2 : q j i = s - z - q j k := by linarith
      rw [h1, h2]; ring
    nlinarith [mul_pos (sub_pos.2 s1) (sub_pos.2 a4)]
  have G1 : G < 1 := by
    rw [hG, div_lt_one D0]
    have : q k j * (1 - q j i) - z * (1 - q k i) - (q j k * q k j - z ^ 2) = (1 - s) * (q k j - z) := by
      have h1 : q k i = s - z - q k j := by linarith
      have h2 : q j i = s - z - q j k := by linarith
      rw [h1, h2]; ring
    nlinarith [mul_pos (sub_pos.2 s1) (sub_pos.2 a6)]
  -- the third product
  have det : 0 < z * z * z + q i j * q j k * q k i + q i k * q j i * q k j - z * (q j k * q k j) - z * (q i k * q k i) - z * (q i j * q j i) := by
    have u1 := sub_pos.2 a1
    have u2 := sub_pos.2 a2
    have u3 := sub_pos.2 a3
    have u4 := sub_pos.2 a4
    have u5 := sub_pos.2 a5
    have u6 := sub_pos.2 a6
    have h1 : 0 < (q i j - z) * (q j k - z) * (q k i - z) + (q i k - z) * (q j i - z) * (q k j - z) := by positivity
    have r1 : q i k - z = (q j i - z) + (q j k - z) - (q i j - z) := by linarith
    have r2 : q k j - z = (q j i - z) + (q j k - z) - (q k i - z) := by linarith
    have key : z * z * z + q i j * q j k * q k i + q i k * q j i * q k j - z * (q j k * q k j) - z * (q i k * q k i) - z * (q i j * q j i)
        = ((q i j - z) * (q j k - z) * (q k i - z) + (q i k - z) * (q j i - z) * (q k j - z)) * s / ((q j i - z) + (q j k - z)) := by
      have h0 : (q j i - z) + (q j k - z) ≠ 0 := by positivity
      rw [eq_div_iff h0]
      have e3 : q i k = s - z - q i j := by linarith
      have e4 : q k j = s - z - q k i := by linarith
      have e5 : s = z + q j i + q j k := by linarith
      rw [e3, e4, e5]; ring
    rw [key]
    exact div_pos (mul_pos h1 (by linarith)) (add_pos u3 u4)
  have I : z + B * q i j + G * q i k < 1 := by
    have e : (1 - (z + B * q i j + G * q i k)) * (q j k * q k j - z ^ 2)
        = (1 - z) * (q j k * q k j - z ^ 2) - q i j * (q j k * (1 - q k i) - z * (1 - q j i)) - q i k * (q k j * (1 - q j i) - z * (1 - q k i)) := by
      linear_combination (-q i j) * hB' - q i k * hG'
    have f : (1 - z) * (q j k * q k j - z ^ 2) - q i j * (q j k * (1 - q k i) - z * (1 - q j i)) - q i k * (q k j * (1 - q j i) - z * (1 - q k i))
        = (z * z * z + q i j * q j k * q k i + q i k * q j i * q k j - z * (q j k * q k j) - z * (q i k * q k i) - z * (q i j * q j i)) * (s - 1) / s := by
      have s0 : s ≠ 0 := by linarith
      rw [eq_div_iff s0]
      have e3 : q i k = s - z - q i j := by linarith
      have e4 : q j k = s - z - q j i := by linarith
      have e5 : q k j = s - z - q k i := by linarith
      rw [e3, e4, e5]; ring
    have : 0 < (1 - (z + B * q i j + G * q i k)) * (q j k * q k j - z ^ 2) := by
      rw [e, f]; exact div_pos (mul_pos det (by linarith)) (by linarith)
    exact sub_pos.1 (pos_of_mul_pos_left this D0.le)
  have gap : q k i < q j i → G < B := by
    intro h
    have e : (q k j - z) * (B - G) = (q j i - q k i) * (1 - G) := by
      have h1 : q k j = s - z - q k i := by linarith
      have h2 : q j k = s - z - q j i := by linarith
      rw [h1] at e2
      rw [h2] at e1
      rw [h1]; linear_combination e2 - e1
    have : 0 < (q k j - z) * (B - G) := e ▸ mul_pos (sub_pos.2 h) (sub_pos.2 G1)
    exact sub_pos.1 (pos_of_mul_pos_right this (sub_pos.2 a6).le)
  refine ⟨fun m => if m = i then 1 else if m = j then B else G, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [TwoBumps.sum3 _ hij hjk hik, ite_eq_left, ite_eq_right hij.symm, ite_eq_right hik.symm, ite_eq_right hjk.symm, hd]
  · exact B1
  · exact G1
  · linear_combination e1
  · linear_combination e2
  · linear_combination I
  · exact gap

theorem _root_.MinimalityExtra.rightAngledSolidWithEqualRowSumsAndCyclicLargerEntriesIsLocallyRupert : RightAngledSolidWithEqualRowSumsAndCyclicLargerEntriesIsLocallyRupert := by
  intro p q z s t i j k hp ho hij hjk hik z0 s1 hd hs hz h1 o1 o2 o3 l1 l2 l3 l4 l5 l6 t0 ts
  obtain ⟨bi, bi1, bij, bik, ei1, ei2, ei3, gi⟩ := normal_row q z s hij hjk hik z0 s1 hd hs hz
  obtain ⟨bj, bj1, bjk, bji, ej1, ej2, ej3, gj⟩ := normal_row q z s hjk hik.symm hij.symm z0 s1 hd hs hz
  obtain ⟨bk, bk1, bki, bkj, ek1, ek2, ek3, gk⟩ := normal_row q z s hik.symm hij hjk.symm z0 s1 hd hs hz
  have si : q i i + q i j + q i k = s := by rw [← TwoBumps.sum3 _ hij hjk hik]; exact hs i
  have sj : q j i + q j j + q j k = s := by rw [← TwoBumps.sum3 _ hij hjk hik]; exact hs j
  have sk : q k i + q k j + q k k = s := by rw [← TwoBumps.sum3 _ hij hjk hik]; exact hs k
  rw [hd] at si sj sk
  have gi' : bi k < bi j := gi (by linarith)
  have gj' : bj i < bj k := gj (by linarith)
  have gk' : bk j < bk i := gk (by linarith)
  have mem : ∀ a : Fin 3, a = i ∨ a = j ∨ a = k := by
    have : ∀ a i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → a = i ∨ a = j ∨ a = k := by decide
    exact fun a => this a i j k hij hjk hik
  obtain ⟨b, hbi, hbj, hbk⟩ : ∃ b : Fin 3 → Fin 3 → ℝ, b i = bi ∧ b j = bj ∧ b k = bk :=
    ⟨fun a => if a = i then bi else if a = j then bj else bk, by simp, by simp [hij.symm], by simp [hik.symm, hjk.symm]⟩
  have pos : ∀ a b, 0 < q a b := fun a b => by
    by_cases h : a = b
    · subst h; rw [hd]; exact z0
    · exact z0.trans (hz a b h)
  have s0 : 0 < s - 1 := by linarith
  have face : HasFacesAroundTheTip q b (fun _ => z / (s - 1)) := by
    have cR : ∀ a, z / (s - 1) * (∑ m, q a m - 1) = z := fun a => by rw [hs]; field_simp
    refine ⟨pos, fun _ => div_pos z0 s0, fun a => by rw [cR, hd], fun a l h => by rw [cR]; exact hz l a h.symm, ?_, ?_, ?_⟩
    · intro a
      rcases mem a with rfl | rfl | rfl
      · rw [hbi]; exact bi1
      · rw [hbj]; exact bj1
      · rw [hbk]; exact bk1
    · intro a l h
      rcases mem a with rfl | rfl | rfl <;> rcases mem l with rfl | rfl | rfl <;> (try exact (h rfl).elim) <;> (first | rw [hbi] | rw [hbj] | rw [hbk])
      all_goals first
        | exact ⟨by assumption, by assumption⟩
    · intro a
      rcases mem a with rfl | rfl | rfl
      · rw [hbi]; exact ei3
      · rw [hbj]; exact ej3
      · rw [hbk]; exact ek3
  have hH : ∀ l : Fin 3, (fun _ : Fin 3 => 1 / s) l < 1 ∧ ∑ m, (fun _ : Fin 3 => 1 / s) m * q l m = 1 := fun l => by
    refine ⟨(div_lt_one (by linarith)).2 s1, ?_⟩
    rw [← Finset.mul_sum, hs]; field_simp
  have arrow : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → b i k < b i j → z * ‖p j‖ ^ 2 < q j k * ‖p k‖ ^ 2 → q i j * ‖p j‖ ^ 2 < q i k * ‖p k‖ ^ 2 →
      RightAngledArrow q b (fun _ => z / (s - 1)) (fun _ => 1 / s) (fun l => ‖p l‖ ^ 2) j k := by
    intro i j k hij hjk hik g m1 m2
    obtain ⟨r, r0, r1, a1, a2, a3, a4⟩ := exists_factor (z / (s - 1)) _ _ _ _ _ _ g m1 m2
    refine ⟨i, r, hij, hjk, hik, r0, r1.le, a1, h1 j i hij.symm, a2, by rw [hd]; exact a3, Or.inr ⟨?_, a4⟩⟩
    exact mul_lt_of_lt_one_left (one_div_pos.2 (by linarith)) r1
  let σ : Fin 3 → Fin 3 := fun a => if a = i then j else if a = j then k else i
  refine rightAngledSolidWithACycleOfArrowsIsLocallyRupert p q b _ _ t univ σ hp face hH ho t0 ts ⟨i, mem_univ _⟩ (fun _ _ => mem_univ _) fun a _ => ?_
  rcases mem a with rfl | rfl | rfl
  · have e : σ a = j := by simp [σ]
    rw [e]; exact arrow k a j hik.symm hij hjk.symm (by rw [hbk]; exact gk') l5 l6
  · have e : σ a = k := by simp [σ, hij.symm]
    rw [e]; exact arrow i a k hij hjk hik (by rw [hbi]; exact gi') l1 l2
  · have e : σ a = i := by simp [σ, hik.symm, hjk.symm]
    rw [e]; exact arrow j a i hjk hik.symm hij.symm (by rw [hbj]; exact gj') l3 l4

theorem _root_.MinimalityExtra.rightAngledSolidWithPiercingSumAboveOneIsLocallyRupert : RightAngledSolidWithPiercingSumAboveOneIsLocallyRupert := by
  intro p q t li pos up low hc t0 ts
  obtain ⟨h, hh⟩ : ∃ h : Fin 3 → ℝ, ∀ a, h a = ∑ m, q a m - 1 := ⟨_, fun _ => rfl⟩
  simp only [← hh] at up low hc
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ a, q a a / h a := ⟨_, rfl⟩
  rw [← hS] at hc
  have S0 : 0 < S := by linarith
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → ℝ, ∀ a, v a = q a a / h a / S := ⟨_, fun _ => rfl⟩
  have v0 : ∀ a, 0 < v a := fun a => by rw [hv]; exact div_pos (div_pos (pos a a) (up a)) S0
  have vs : v 0 + v 1 + v 2 = 1 := by
    rw [hv, hv, hv, ← add_div, ← add_div, div_eq_one_iff_eq S0.ne', hS, Fin.sum_univ_three]
  have vc : ∀ a, h a * v a < q a a := fun a => by
    have : v a < q a a / h a := by rw [hv]; exact div_lt_self (div_pos (pos a a) (up a)) hc
    rwa [lt_div_iff₀ (up a), mul_comm] at this
  have vl : ∀ a l, h a * v l < q a l := fun a l => by
    by_cases e : a = l
    · subst e; exact vc a
    have f := low l a e
    have g := mul_lt_mul_of_pos_right (vc l) (up a)
    refine lt_of_mul_lt_mul_left ?_ (up l).le
    nlinarith
  have hD := MinimalityExtra.TwistedTriangles.det_ne li (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  refine triangularShadowIsLocallyRupert _ (Minimality.TriangularShadow.hasTriangularShadow_of_weights (a := p 0) (b := p 1) (c := p 2) (u := ∑ l, v l • p l)
    (by simp) (by simp) (by simp) ?_ ?_)
  · have e : Minimality.det3 (p 1 - p 0) (p 2 - p 0) (∑ l, v l • p l) = (v 0 + v 1 + v 2) * Minimality.det3 (p 0) (p 1) (p 2) := by
      simp only [Fin.sum_univ_three, Minimality.det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e, vs, one_mul]; exact hD
  · intro w hw h0 h1 h2
    simp only [mem_union, mem_insert, mem_singleton, mem_image, mem_univ, true_and] at hw
    rcases hw with (rfl | rfl | rfl | rfl) | ⟨a, rfl⟩
    · have s1 : 0 < 1 - ∑ l, t l := sub_pos.2 ts
      refine ⟨1 - ∑ l, t l, t 0 + (1 - ∑ l, t l) * v 0, t 1 + (1 - ∑ l, t l) * v 1, t 2 + (1 - ∑ l, t l) * v 2,
        add_pos_of_nonneg_of_pos (t0 0) (mul_pos s1 (v0 0)), add_pos_of_nonneg_of_pos (t0 1) (mul_pos s1 (v0 1)), add_pos_of_nonneg_of_pos (t0 2) (mul_pos s1 (v0 2)), ?_, ?_⟩
      · rw [Fin.sum_univ_three]; linear_combination (1 - (t 0 + t 1 + t 2)) * vs
      · simp only [Fin.sum_univ_three]; module
    · exact (h0 rfl).elim
    · exact (h1 rfl).elim
    · exact (h2 rfl).elim
    · have e : q a 0 + q a 1 + q a 2 = h a + 1 := by rw [hh, Fin.sum_univ_three]; ring
      refine ⟨-h a, q a 0 - h a * v 0, q a 1 - h a * v 1, q a 2 - h a * v 2, sub_pos.2 (vl a 0), sub_pos.2 (vl a 1), sub_pos.2 (vl a 2), ?_, ?_⟩
      · linear_combination e - h a * vs
      · simp only [Fin.sum_univ_three]; module

theorem _root_.MinimalityExtra.rightAngledSolidWithEqualLengthsAndChiralCoordinatesIsLocallyRupert : RightAngledSolidWithEqualLengthsAndChiralCoordinatesIsLocallyRupert := by
  intro p z x y t hp ho hn z0 zx zy hs ne t0 ts
  by_cases big : 1 ≤ x ∨ 1 ≤ y
  · exact cyclicTriangleBelowRightAnglesIsLocallyRupert p z x y t hp ho t0 ts z0 zx zy big
  rw [not_or, not_le, not_le] at big
  obtain ⟨x1, y1⟩ := big
  obtain ⟨q, hq⟩ : ∃ q : Fin 3 → Fin 3 → ℝ, q = ![![z, x, y], ![y, z, x], ![x, y, z]] := ⟨_, rfl⟩
  rw [← hq]
  have hd : ∀ a, q a a = z := fun a => by subst hq; fin_cases a <;> rfl
  have hr : ∀ a, ∑ m, q a m = z + x + y := fun a => by subst hq; fin_cases a <;> simp [Fin.sum_univ_three] <;> ring
  have hz : ∀ a b, a ≠ b → z < q a b := fun a b h => by subst hq; fin_cases a <;> fin_cases b <;> first | exact (h rfl).elim | simpa
  have h1 : ∀ a b, a ≠ b → q a b < 1 := fun a b h => by subst hq; fin_cases a <;> fin_cases b <;> first | exact (h rfl).elim | simpa
  obtain ⟨E, hE⟩ : ∃ E, E = ‖p 0‖ ^ 2 := ⟨_, rfl⟩
  have W : ∀ l, ‖p l‖ ^ 2 = E := fun l => by rw [hE, hn l 0]
  have E0 : 0 < E := hE ▸ pow_pos (norm_pos_iff.2 (hp.ne_zero 0)) 2
  have key : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → z < q j k → z < q k i → z < q i j → q i j < q i k → q j k < q j i → q k i < q k j →
      IsLocallyRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m) := by
    intro i j k hij hjk hik m1 m2 m3 o1 o2 o3
    refine rightAngledSolidWithEqualRowSumsAndCyclicLargerEntriesIsLocallyRupert p q z _ t i j k hp ho hij hjk hik z0 hs hd hr hz h1 o1 o2 o3 ?_ ?_ ?_ ?_ ?_ ?_ t0 ts
    all_goals (simp only [W]; exact mul_lt_mul_of_pos_right (by assumption) E0)
  rcases lt_or_gt_of_ne ne with h | h
  · refine key 0 1 2 (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;> subst hq <;> simpa
  · refine key 0 2 1 (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ ?_ ?_ <;> subst hq <;> simpa

theorem independent_of_lengths {p : Fin 3 → ℝ³} {L : Fin 3 → ℝ} (hL : ∀ l, 0 < L l) (hp : ∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) : LinearIndependent ℝ p := by
  refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun a h => ?_) fun a b h => by
    change ⟪p a, p b⟫ = 0
    rw [hp, ite_eq_right h]
  have := hp a a
  rw [h, inner_zero_left, ite_eq_left rfl] at this
  exact (pow_pos (hL a) 2).ne this

/-- With a tip at the origin, a sum of piercing numbers above `1` gives local Rupert. -/
theorem piercing_above_one {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {x : Fin 7 → ℝ³} (hx : x = ![p 0, p 1, p 2, ∑ m, q 0 m • p m, ∑ m, q 1 m • p m, ∑ m, q 2 m • p m, 0])
    (hf : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m)
    (hc : 1 < ∑ a, q a a / (∑ m, q a m - 1)) : IsLocallyRupert (Finset.univ.image x) := by
  have faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m := fun t ht =>
    hf t (by simp only [mem_insert, mem_singleton] at ht ⊢; tauto)
  have hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6) := fun i => by
    subst hx; fin_cases i <;> simp [Fin.sum_univ_three]
  obtain ⟨t, f, H⟩ := TipPiercing.exists_cap faces hq
  exact H.triangle (by simpa only [Fin.sum_univ_three] using hc)

/-- The image of the seven points is the solid with the tip at the origin. -/
theorem image_points (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) :
    Finset.univ.image ![p 0, p 1, p 2, ∑ m, q 0 m • p m, ∑ m, q 1 m • p m, ∑ m, q 2 m • p m, 0]
      = {∑ l, (0 : ℝ) • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m := by
  have h3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have h7 : (Finset.univ : Finset (Fin 7)) = {6, 0, 1, 2, 3, 4, 5} := by decide
  rw [h7, h3]
  ext w
  simp
  tauto

theorem _root_.MinimalityExtra.rightAngledSolidWithCyclicCoordinatesOutsideTheFamilyIsRupert : RightAngledSolidWithCyclicCoordinatesOutsideTheFamilyIsRupert := by
  intro p q L Lpos hp x hx hf hs c1 c2 c3 c4 hne t t0 ts
  by_cases hL : ∃ a b, L a ≠ L b
  · exact rightAngledSolidWithCyclicCoordinatesIsRupert p q L Lpos hp x hx hf hs c1 c2 c3 c4 hL t t0 ts.le
  push Not at hL
  have eL : ∀ a b, ⟪p a, p b⟫ = if a = b then L 0 ^ 2 else 0 := fun a b => by rw [hp, hL a 0]
  have F := TwoBumps.faces_of_type hx hf hs
  have li := independent_of_lengths Lpos hp
  have ho : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0 := fun l m h => by rw [hp, ite_eq_right h]
  have off : ∀ a, |q a (a + 1) - q a (a + 2)| = |q 0 1 - q 1 0| ∧ ∑ m, q a m - q a a = q 0 1 + q 1 0 := fun a => by
    have e1 : q 1 2 = q 0 1 := c1.symm
    have e2 : q 2 0 = q 0 1 := by rw [← c2, e1]
    have e3 : q 2 1 = q 1 0 := c3.symm
    have e4 : q 0 2 = q 1 0 := by rw [← c4, e3]
    fin_cases a <;> refine ⟨?_, by simp [Fin.sum_univ_three, e1, e2, e3, e4]; try ring⟩
    · simp [e4]
    · simp [e1, show (1 : Fin 3) + 2 = 0 from rfl]
    · simp [e2, e3, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  by_cases hd : ∃ a b, q a a ≠ q b b
  · by_cases hsum : 1 < q 0 1 + q 1 0
    · refine rightAngledSolidWithEqualLengthsIsRupertByTwoBumps p q (L 0) |q 0 1 - q 1 0| (Lpos 0) eL x hx hf hs (fun a => ∑ m, q a m - 1) (fun a => by rw [Fin.sum_univ_three])
        (fun a => by have := (off a).2; linarith) (fun a => (off a).1) ?_ t t0 ts.le
      obtain ⟨a, b, h⟩ := hd
      exact ⟨a, b, Or.inl h⟩
    -- the sum of the piercing numbers is larger than 1
    have big : ∀ a, 1 ≤ q a a / TwoBumps.height q a := fun a => (one_le_div (F.up a)).2 (by
      have := (off a).2; unfold TwoBumps.height; rw [Fin.sum_univ_three] at this; linarith)
    have eh : ∀ a, TwoBumps.height q a = ∑ m, q a m - 1 := fun a => by rw [Fin.sum_univ_three]; rfl
    refine IsLocallyRupert.isRupert (rightAngledSolidWithPiercingSumAboveOneIsLocallyRupert p q t li F.pos (fun a => eh a ▸ F.up a) (fun a l h => by rw [← eh, ← eh]; exact F.low a l h) ?_ t0 ts)
    simp only [← eh]
    rw [Fin.sum_univ_three]; linarith [big 0, big 1, big 2]
  push Not at hd
  have ne : q 0 1 ≠ q 1 0 := by
    rcases hne with ⟨a, b, h⟩ | ⟨a, b, h⟩ | h
    · exact (h (hL a b)).elim
    · exact (h (hd a b)).elim
    · exact h
  have R0 : 0 < q 0 0 + q 0 1 + q 1 0 - 1 := by
    have := F.up 0
    rw [TwoBumps.height, show q 0 2 = q 1 0 by rw [← c4, ← c3]] at this; exact this
  have eq : q = ![![q 0 0, q 0 1, q 1 0], ![q 1 0, q 0 0, q 0 1], ![q 0 1, q 1 0, q 0 0]] := by
    funext a b
    fin_cases a <;> fin_cases b <;> simp [← c1, ← c2, ← c3, ← c4, hd 1 0, hd 2 0]
  have z0 : 0 < q 0 0 := F.pos _ _
  have low : ∀ l : Fin 3, l ≠ 0 → q 0 0 < q l 0 := fun l h => by
    have := F.low 0 l h
    have e : TwoBumps.height q l = TwoBumps.height q 0 := by
      have a := (off l).2
      have b := (off 0).2
      rw [Fin.sum_univ_three] at a b
      unfold TwoBumps.height
      rw [hd l 0] at a; linarith [hd l 0]
    rw [e, mul_comm] at this
    exact lt_of_mul_lt_mul_left this (F.up 0).le
  have zx : q 0 0 < q 0 1 := by
    have := low 2 (by decide); rwa [show q 2 0 = q 0 1 by rw [← c2, ← c1]] at this
  have zy : q 0 0 < q 1 0 := low 1 (by decide)
  have := rightAngledSolidWithEqualLengthsAndChiralCoordinatesIsLocallyRupert p (q 0 0) (q 0 1) (q 1 0) t li ho
    (fun l m => by
      have h := (eL l l).trans (by rw [ite_eq_left rfl, ← show ⟪p m, p m⟫ = L 0 ^ 2 by rw [eL, ite_eq_left rfl]])
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h)
    z0 zx zy (by linarith) ne t0 ts
  rw [← eq] at this
  exact IsLocallyRupert.isRupert this

/-! ## Failure of the two bumps -/

theorem continuous_lt_nearby {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a : ℝ} (s : Set ℝ) (h : f a < g a) : ∀ᶠ r in 𝓝[s] a, f r < g r :=
  nhdsWithin_le_nhds (hf.continuousAt.eventually_lt hg.continuousAt h)

/-- The columns off the diagonal of a row, the smaller entry first. -/
theorem smaller_column (q : Fin 3 → Fin 3 → ℝ) (a : Fin 3) : ∃ j k : Fin 3, a ≠ j ∧ j ≠ k ∧ a ≠ k ∧ q a j ≤ q a k ∧ |q a (a + 1) - q a (a + 2)| = q a k - q a j ∧
    ∑ m, q a m - q a a - 1 = q a j + q a k - 1 := by
  have key : ∀ j k : Fin 3, a ≠ j → j ≠ k → a ≠ k → (j = a + 1 ∧ k = a + 2) ∨ (j = a + 2 ∧ k = a + 1) → q a j ≤ q a k → ∃ j k : Fin 3, a ≠ j ∧ j ≠ k ∧ a ≠ k ∧ q a j ≤ q a k ∧
      |q a (a + 1) - q a (a + 2)| = q a k - q a j ∧ ∑ m, q a m - q a a - 1 = q a j + q a k - 1 := by
    intro j k h1 h2 h3 e h
    refine ⟨j, k, h1, h2, h3, h, ?_, by rw [TwoBumps.sum3 _ h1 h2 h3]; ring⟩
    rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
  have n : ∀ a : Fin 3, a ≠ a + 1 ∧ a + 1 ≠ a + 2 ∧ a ≠ a + 2 := by decide
  obtain ⟨n1, n2, n3⟩ := n a
  rcases le_total (q a (a + 1)) (q a (a + 2)) with h | h
  · exact key _ _ n1 n2 n3 (.inl ⟨rfl, rfl⟩) h
  · exact key _ _ n3 n2.symm n1 (.inr ⟨rfl, rfl⟩) h

theorem relabel {i j k i' j' k' : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hij' : i' ≠ j') (hjk' : j' ≠ k') (hik' : i' ≠ k') :
    ∃ π : Equiv.Perm (Fin 3), π i = i' ∧ π j = j' ∧ π k = k' := by
  revert i j k i' j' k'; decide

/-- The two numbers of nested intervals are close. -/
theorem nested_spread {S T d e D E ε : ℝ} (S0 : 0 < S) (T0 : 0 < T) (ε1 : |ε| = 1) (d0 : 0 ≤ d) (dD : d ≤ D) (D1 : D < 1) (hE : |e - d| ≤ E) (nest : |S - T| ≤ |S * e - T * d|) :
    |(1 + ε * d) / S - (1 + ε * e) / T| ≤ 2 * E / ((1 - D) * T) := by
  have X : |S * e - T * d| * (1 - D) ≤ S * E := by
    have : |S * e - T * d| ≤ S * E + D * |S * e - T * d| := by
      calc |S * e - T * d| = |S * (e - d) + d * (S - T)| := by congr 1; ring
        _ ≤ |S * (e - d)| + |d * (S - T)| := abs_add_le _ _
        _ = S * |e - d| + d * |S - T| := by rw [abs_mul, abs_mul, abs_of_pos S0, abs_of_nonneg d0]
        _ ≤ S * E + D * |S * e - T * d| := add_le_add (mul_le_mul_of_nonneg_left hE S0.le) (mul_le_mul dD nest (abs_nonneg _) (d0.trans dD))
    linarith
  have num : |T * (1 + ε * d) - S * (1 + ε * e)| ≤ 2 * |S * e - T * d| := by
    calc |T * (1 + ε * d) - S * (1 + ε * e)| = |(T - S) - ε * (S * e - T * d)| := by congr 1; ring
      _ ≤ |T - S| + |ε * (S * e - T * d)| := abs_sub _ _
      _ ≤ 2 * |S * e - T * d| := by rw [abs_mul, ε1, one_mul, abs_sub_comm]; linarith
  have D0 : 0 < 1 - D := by linarith
  have e1 : (1 + ε * d) / S - (1 + ε * e) / T = (T * (1 + ε * d) - S * (1 + ε * e)) / (S * T) := by field_simp
  rw [e1, abs_div, abs_of_pos (mul_pos S0 T0), div_le_div_iff₀ (mul_pos S0 T0) (mul_pos D0 T0)]
  have := mul_le_mul_of_nonneg_right num (mul_pos D0 T0).le
  nlinarith [mul_le_mul_of_nonneg_right X T0.le]

/-- The comparison at the far corner of the rectangle. -/
theorem corner_bound {m M Δ u v U U' : ℝ} (_ : 0 ≤ m) (mu : m ≤ u) (mv : m ≤ v) (mM : m ≤ M) (hΔ : Δ = 1 - M - u - v) (U1 : 1 ≤ U')
    (h : ((1 - M) * (1 + U') / 2 - u) * (Δ + (M - m)) ≤ ((1 - m) * (1 + U) / 2 - u) * Δ) : (M - m) * (2 * m * U') ≤ Δ * (1 - m) * (U - U') := by
  have a : 2 * m * U' ≤ u * (U' - 1) + v * (U' + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right mu (by linarith : 0 ≤ U' - 1), mul_le_mul_of_nonneg_right mv (by linarith : 0 ≤ U' + 1)]
  have b := mul_le_mul_of_nonneg_left a (sub_nonneg.2 mM)
  have e : 2 * (((1 - M) * (1 + U') / 2 - u) * (Δ + (M - m)) - ((1 - m) * (1 + U) / 2 - u) * Δ)
      = Δ * (1 - m) * (U' - U) + (M - m) * (u * (U' - 1) + v * (U' + 1)) := by
    rw [hΔ]; ring
  linarith

theorem _root_.MinimalityExtra.equalLengthSolidThatIsNotRupertHasNestedRows : EqualLengthSolidThatIsNotRupertHasNestedRows := by
  intro p q ℓ ℓ0 hp x hx hf hs t t0 ts hN c S d hc hS hd
  have F := TwoBumps.faces_of_type hx hf hs
  have li := independent_of_lengths (L := fun _ => ℓ) (fun _ => ℓ0) hp
  obtain ⟨R, hR⟩ : ∃ R : Fin 3 → ℝ, ∀ a, R a = TwoBumps.height q a := ⟨_, fun _ => rfl⟩
  have eR : ∀ a, R a = ∑ m, q a m - 1 := fun a => by rw [hR, Fin.sum_univ_three]; rfl
  have R0 : ∀ a, 0 < R a := fun a => by rw [hR]; exact F.up a
  have c0 : ∀ a, 0 < c a := fun a => by rw [hc, ← eR]; exact div_pos (F.pos _ _) (R0 a)
  have cR : ∀ a, c a * R a = q a a := fun a => by rw [hc, ← eR]; exact div_mul_cancel₀ _ (R0 a).ne'
  have sumc : ∑ a, c a ≤ 1 := by
    by_contra h
    refine hN (IsLocallyRupert.isRupert (rightAngledSolidWithPiercingSumAboveOneIsLocallyRupert p q t li F.pos (fun a => eR a ▸ R0 a) (fun a l h => ?_) ?_ t0 ts))
    · rw [← eR, ← eR, hR, hR]; exact F.low a l h
    · simp only [← eR, ← cR, mul_div_assoc, div_self (R0 _).ne', mul_one]; exact not_le.1 h
  have c1 : ∀ a, c a < 1 := fun a => by
    have := sumc
    rw [Fin.sum_univ_three] at this
    have h0 := c0 0
    have h1 := c0 1
    have h2 := c0 2
    fin_cases a <;> simp <;> linarith
  have eS : ∀ a, S a = R a * (1 - c a) := fun a => by rw [hS, mul_sub, mul_one, mul_comm (R a), cR, eR]; ring
  have S0 : ∀ a, 0 < S a := fun a => by rw [eS]; exact mul_pos (R0 a) (sub_pos.2 (c1 a))
  have eSq : ∀ a, S a = R a - q a a := fun a => by rw [hS, eR]; ring
  -- the two bumps at a view
  have pass : ∀ (π : Equiv.Perm (Fin 3)) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → ∀ v : Fin 3 → ℝ, v i + v j + v k = 1 → 0 < v j → 0 < v k →
      q i i < R i * v i → R j * v j < q j j → R k * v k < q k k → q (π i) (π i) < R (π i) * v i → R (π j) * v j < q (π j) (π j) → R (π k) * v k < q (π k) (π k) →
      (q i j - R i * v j) * (R (π i) * v i - q (π i) (π i)) < (q (π i) (π j) - R (π i) * v j) * (R i * v i - q i i) →
      (q i k - R i * v k) * (R (π i) * v i - q (π i) (π i)) < (q (π i) (π k) - R (π i) * v k) * (R i * v i - q i i) → False := by
    intro π i j k hij hjk hik v hv vj vk a1 a2 a3 a4 a5 a6 a7 a8
    exact hN (rightAngledSolidIsRupertByTwoBumpsOnATriangle p q (fun _ => ℓ) π i j k hij hjk hik (fun _ => ℓ0) hp x hx hf hs (fun _ => rfl) R v
      (fun a => by rw [eR, Fin.sum_univ_three]) hv vj vk a1 a2 a3 a4 a5 a6 a7 a8 t t0 ts.le)
  -- close to the axis
  have origin : ∀ (π : Equiv.Perm (Fin 3)) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k → q i j * S (π i) < q (π i) (π j) * S i → q i k * S (π i) < q (π i) (π k) * S i → False := by
    intro π i j k hij hjk hik h1 h2
    have own : ∀ a, q a a < R a := fun a => by have := S0 a; rw [eSq] at this; linarith
    have low : ∀ a, ∀ᶠ r : ℝ in 𝓝[>] 0, R a * r < q a a := fun a =>
      continuous_lt_nearby (by fun_prop) continuous_const _ (by simpa using F.pos a a)
    have high : ∀ a, ∀ᶠ r : ℝ in 𝓝[>] 0, q a a < R a * (1 - 2 * r) := fun a =>
      continuous_lt_nearby continuous_const (by fun_prop) _ (by simpa using own a)
    have ineq : ∀ j j' : Fin 3, q i j * S (π i) < q (π i) j' * S i → ∀ᶠ r : ℝ in 𝓝[>] 0,
        (q i j - R i * r) * (R (π i) * (1 - 2 * r) - q (π i) (π i)) < (q (π i) j' - R (π i) * r) * (R i * (1 - 2 * r) - q i i) := fun j j' h =>
      continuous_lt_nearby (by fun_prop) (by fun_prop) _ (by simpa [← eSq] using h)
    have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    obtain ⟨r, r0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := (pos.and ((high i).and ((low j).and ((low k).and ((high (π i)).and ((low (π j)).and ((low (π k)).and
      ((ineq j _ h1).and (ineq k _ h2))))))))).exists
    let v : Fin 3 → ℝ := fun l => if l = i then 1 - 2 * r else r
    have vi : v i = 1 - 2 * r := by simp [v]
    have vj : v j = r := by simp [v, hij.symm]
    have vk : v k = r := by simp [v, hik.symm]
    refine pass π i j k hij hjk hik v (by rw [vi, vj, vk]; ring) (vj ▸ r0) (vk ▸ r0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [vi, vj, vk] <;> assumption
  have dval : ∀ a, ∃ j k : Fin 3, a ≠ j ∧ j ≠ k ∧ a ≠ k ∧ q a j = (1 + S a - d a) / 2 ∧ q a k = (1 + S a + d a) / 2 ∧ 0 ≤ d a := by
    intro a
    obtain ⟨j, k, h1, h2, h3, h4, h5, h6⟩ := smaller_column q a
    rw [← hd] at h5
    rw [← hS] at h6
    exact ⟨j, k, h1, h2, h3, by linarith, by linarith, by linarith⟩
  have nest : ∀ a b, |S a - S b| ≤ |S a * d b - S b * d a| := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    obtain ⟨j, k, h1, h2, h3, e1, e2, -⟩ := dval a
    obtain ⟨j', k', g1, g2, g3, f1, f2, -⟩ := dval b
    obtain ⟨π, p1, p2, p3⟩ := relabel h1 h2 h3 g1 g2 g3
    have q1 : π.symm b = a := by rw [← p1, Equiv.symm_apply_apply]
    have q2 : π.symm j' = j := by rw [← p2, Equiv.symm_apply_apply]
    have q3 : π.symm k' = k := by rw [← p3, Equiv.symm_apply_apply]
    by_contra h
    rw [not_le] at h
    obtain ⟨l1, l2⟩ := abs_lt.1 (show |S a * d b - S b * d a| < |S a - S b| from h)
    rcases le_total (S a) (S b) with s | s
    · rw [abs_of_nonpos (sub_nonpos.2 s)] at l1 l2
      refine origin π.symm b j' k' g1 g2 g3 ?_ ?_ <;> rw [q1] <;> simp only [q2, q3, e1, e2, f1, f2] <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.2 s)] at l1 l2
      refine origin π a j k h1 h2 h3 ?_ ?_ <;> rw [p1] <;> simp only [p2, p3, e1, e2, f1, f2] <;> linarith
  -- close to the far corner
  have spread : (∀ a b, a ≠ b → q a b < 1) → ∀ i r, (∀ a, c i ≤ c a) → (∀ a, c a ≤ c r) → ∀ D E, (∀ a, d a ≤ D) → D < 1 → (∀ a b, d a - d b ≤ E) →
      (c r - c i) * c i * (1 - D) ^ 2 ≤ (1 - ∑ a, c a) * (1 - c i) * E := by
    intro q1 i r cmin cmax D E dD D1 dE
    have E0 : 0 ≤ E := by simpa using dE i i
    rcases (cmin r).eq_or_lt with e | lt
    · rw [← e, sub_self, zero_mul, zero_mul]
      exact mul_nonneg (mul_nonneg (sub_nonneg.2 sumc) (sub_nonneg.2 (c1 i).le)) E0
    have ir : i ≠ r := fun e => lt.ne (by rw [e])
    obtain ⟨j, k, h1, h2, h3, e1, e2, di⟩ := dval i
    obtain ⟨j', k', g1, g2, g3, f1, f2, dr⟩ := dval r
    obtain ⟨π, p1, p2, p3⟩ := relabel h1 h2 h3 g1 g2 g3
    have sm : ∑ a, c a = c r + c j' + c k' := TwoBumps.sum3 c g1 g2 g3
    have le : ∀ l, i ≠ l → r ≠ π l → c (π l) ≤ c l := by
      intro l hl hl'
      by_cases a : π l = i
      · rw [a]; exact cmin l
      by_cases b : l = r
      · exact b ▸ cmax _
      have third : ∀ i r x y : Fin 3, i ≠ r → x ≠ i → x ≠ r → y ≠ i → y ≠ r → x = y := by decide
      rw [third i r (π l) l ir a hl'.symm hl.symm b]
    have lj : c j' ≤ c j := p2 ▸ le j h1 (p2 ▸ g1)
    have lk : c k' ≤ c k := p3 ▸ le k h3 (p3 ▸ g3)
    have mj := cmin j'
    have mk := cmin k'
    have mr := cmin r
    have not_both : ¬ ((q i j - R i * c j') * (R r * (1 - c j' - c k') - q r r) < (q r j' - R r * c j') * (R i * (1 - c j' - c k') - q i i) ∧
        (q i k - R i * c k') * (R r * (1 - c j' - c k') - q r r) < (q r k' - R r * c k') * (R i * (1 - c j' - c k') - q i i)) := by
      rintro ⟨A1, A2⟩
      have ev : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → f 1 < g 1 → ∀ᶠ s in 𝓝[<] (1 : ℝ), f s < g s :=
        fun f g hf hg h => continuous_lt_nearby hf hg _ h
      have B1 := ev (fun s => (q i j - R i * (s * c j')) * (R r * (1 - s * c j' - s * c k') - q r r)) (fun s => (q r j' - R r * (s * c j')) * (R i * (1 - s * c j' - s * c k') - q i i))
        (by fun_prop) (by fun_prop) (by simpa only [one_mul] using A1)
      have B2 := ev (fun s => (q i k - R i * (s * c k')) * (R r * (1 - s * c j' - s * c k') - q r r)) (fun s => (q r k' - R r * (s * c k')) * (R i * (1 - s * c j' - s * c k') - q i i))
        (by fun_prop) (by fun_prop) (by simpa only [one_mul] using A2)
      have lo : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s := ev (fun _ => 0) (fun s => s) continuous_const continuous_id one_pos
      have hi : ∀ᶠ s in 𝓝[<] (1 : ℝ), s < 1 := self_mem_nhdsWithin
      obtain ⟨s, s0, s1, C1, C2⟩ := (lo.and (hi.and (B1.and B2))).exists
      let v : Fin 3 → ℝ := fun l => if l = j then s * c j' else if l = k then s * c k' else 1 - s * c j' - s * c k'
      have vi : v i = 1 - s * c j' - s * c k' := by simp [v, h1, h3]
      have vj : v j = s * c j' := by simp [v]
      have vk : v k = s * c k' := by simp [v, h2.symm]
      have less : ∀ a b : Fin 3, c a ≤ c b → R b * (s * c a) < q b b := fun a b h => by
        rw [← cR b, mul_comm (c b)]
        exact mul_lt_mul_of_pos_left ((mul_lt_of_lt_one_left (c0 a) s1).trans_le h) (R0 b)
      have big : ∀ a : Fin 3, c a ≤ c r → q a a < R a * (1 - s * c j' - s * c k') := fun a h => by
        rw [← cR a, mul_comm (c a)]
        refine mul_lt_mul_of_pos_left ?_ (R0 a)
        have u := mul_lt_of_lt_one_left (c0 j') s1
        have w := mul_lt_of_lt_one_left (c0 k') s1
        linarith
      refine pass π i j k h1 h2 h3 v (by rw [vi, vj, vk]; ring) (vj ▸ mul_pos s0 (c0 _)) (vk ▸ mul_pos s0 (c0 _)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [vi, vj, vk, p1, p2, p3]
      · exact big i (cmax i)
      · exact less j' j lj
      · exact less k' k lk
      · exact big r le_rfl
      · exact less j' j' le_rfl
      · exact less k' k' le_rfl
      · exact C1
      · exact C2
    have Δ0 : 0 ≤ 1 - ∑ a, c a := sub_nonneg.2 sumc
    have D0 : 0 < 1 - D := by linarith
    -- one of the two columns
    have one : ∀ (l l' : Fin 3) (u w ε : ℝ), |ε| = 1 → q i l = S i * (1 + (1 + ε * d i) / S i) / 2 → q r l' = S r * (1 + (1 + ε * d r) / S r) / 2 →
        1 ≤ (1 + ε * d r) / S r → 1 - D ≤ 1 + ε * d r → c i ≤ u → c i ≤ w → ∑ a, c a = c r + u + w →
        ¬ (q i l - R i * u) * (R r * (1 - u - w) - q r r) < (q r l' - R r * u) * (R i * (1 - u - w) - q i i) →
        (c r - c i) * c i * (1 - D) ^ 2 ≤ (1 - ∑ a, c a) * (1 - c i) * E := by
      intro l l' u w ε ε1 qi qr U1 UD mu mw hsum h
      obtain ⟨U, hU⟩ : ∃ U, U = (1 + ε * d i) / S i := ⟨_, rfl⟩
      obtain ⟨U', hU'⟩ : ∃ U', U' = (1 + ε * d r) / S r := ⟨_, rfl⟩
      obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = 1 - ∑ a, c a := ⟨_, rfl⟩
      rw [← hU] at qi
      rw [← hU'] at qr U1
      have vi : q i l - R i * u = R i * ((1 - c i) * (1 + U) / 2 - u) := by rw [qi, eS]; ring
      have vr : q r l' - R r * u = R r * ((1 - c r) * (1 + U') / 2 - u) := by rw [qr, eS]; ring
      have di' : R i * (1 - u - w) - q i i = R i * (Δ + (c r - c i)) := by rw [← cR, hΔ, hsum]; ring
      have dr' : R r * (1 - u - w) - q r r = R r * Δ := by rw [← cR, hΔ, hsum]; ring
      rw [not_lt, vi, vr, di', dr'] at h
      have h' : ((1 - c r) * (1 + U') / 2 - u) * (Δ + (c r - c i)) ≤ ((1 - c i) * (1 + U) / 2 - u) * Δ := by
        refine le_of_mul_le_mul_left ?_ (mul_pos (R0 i) (R0 r))
        linear_combination h
      have key := corner_bound (c0 i).le mu mw (cmin r) (by rw [hΔ, hsum]; ring) U1 h'
      have sp : |U - U'| ≤ 2 * E / ((1 - D) * S r) := by
        rw [hU, hU']
        exact nested_spread (S0 i) (S0 r) ε1 di (dD i) D1 (abs_le.2 ⟨by linarith [dE i r], dE r i⟩) (nest i r)
      have low : (1 - D) / S r ≤ U' := hU' ▸ div_le_div_of_nonneg_right UD (S0 r).le
      have Δ0' : 0 ≤ Δ := hΔ ▸ Δ0
      have i1 : 0 ≤ 1 - c i := sub_nonneg.2 (c1 i).le
      have m0 := (c0 i).le
      have δ0 : 0 ≤ c r - c i := sub_nonneg.2 (cmin r)
      have chain : (c r - c i) * (2 * c i * ((1 - D) / S r)) ≤ Δ * (1 - c i) * (2 * E / ((1 - D) * S r)) :=
        calc _ ≤ (c r - c i) * (2 * c i * U') := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low (by linarith)) δ0
          _ ≤ Δ * (1 - c i) * (U - U') := key
          _ ≤ _ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans sp) (mul_nonneg Δ0' i1)
      have Sr := S0 r
      have := mul_le_mul_of_nonneg_right chain (by positivity : 0 ≤ (1 - D) * S r / 2)
      rw [← hΔ]
      calc (c r - c i) * c i * (1 - D) ^ 2 = (c r - c i) * (2 * c i * ((1 - D) / S r)) * ((1 - D) * S r / 2) := by field_simp
        _ ≤ Δ * (1 - c i) * (2 * E / ((1 - D) * S r)) * ((1 - D) * S r / 2) := this
        _ = Δ * (1 - c i) * E := by field_simp
    have U1 : ∀ (l l' : Fin 3), r ≠ l → l ≠ l' → r ≠ l' → S r ≤ q r l := fun l l' a b e => by
      have := TwoBumps.sum3 (q r) a b e
      have := q1 r l' e
      rw [hS]; linarith
    have Sr := S0 r
    have Si := S0 i
    have dr1 := dD r
    rcases not_and_or.1 not_both with h | h
    · refine one j j' (c j') (c k') (-1) (by simp) (by rw [e1]; field_simp; ring) (by rw [f1]; field_simp; ring) ?_ (by linarith) mj mk sm h
      have := U1 j' k' g1 g2 g3
      rw [one_le_div Sr]; linarith
    · refine one k k' (c k') (c j') 1 (by simp) (by rw [e2]; field_simp; ring) (by rw [f2]; field_simp; ring) ?_ (by linarith) mk mj (by rw [sm]; ring) ?_
      · have := U1 k' j' g3 g2.symm g1
        rw [one_le_div Sr]; linarith
      · rwa [show 1 - c k' - c j' = 1 - c j' - c k' by ring]
  refine ⟨sumc, nest, fun q1 => ⟨spread q1, fun h1 a b => ?_⟩⟩
  obtain ⟨i, -, cmin⟩ := exists_min_image univ c univ_nonempty
  obtain ⟨r, -, cmax⟩ := exists_max_image univ c univ_nonempty
  obtain ⟨m, -, dmax⟩ := exists_max_image univ d univ_nonempty
  have d0 : ∀ a, 0 ≤ d a := fun a => by rw [hd]; exact abs_nonneg _
  have D1 : d m < 1 := by
    obtain ⟨j, k, g1, g2, g3, h4, h5, -⟩ := smaller_column q m
    have := q1 m k g3
    have := F.pos m j
    rw [hd, h5]; linarith
  have := spread q1 i r (fun a => cmin a (mem_univ _)) (fun a => cmax a (mem_univ _)) (d m) (d m) (fun a => dmax a (mem_univ _)) D1
    (fun a b => by linarith [dmax a (mem_univ _), d0 b])
  rw [h1, sub_self, zero_mul, zero_mul] at this
  have le : c r ≤ c i := by
    by_contra h
    have h1 : 0 < c r - c i := by linarith [not_le.1 h]
    have h2 : 0 < (1 - d m) ^ 2 := pow_pos (by linarith) 2
    exact absurd this (not_le.2 (mul_pos (mul_pos h1 (c0 i)) h2))
  exact le_antisymm ((cmax a (mem_univ _)).trans (le.trans (cmin b (mem_univ _)))) ((cmax b (mem_univ _)).trans (le.trans (cmin a (mem_univ _))))

/-! ## A box without a cyclic symmetry -/

/-- The normals of the faces in the box. -/
theorem box_row (q : Fin 3 → Fin 3 → ℝ) (off : ∀ a b, a ≠ b → 19 / 25 ≤ q a b ∧ q a b ≤ 41 / 50) (dg : ∀ a, 1 / 4 ≤ q a a ∧ q a a ≤ 31 / 100)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ∃ β : Fin 3 → ℝ, β i = 1 ∧ 0 ≤ β j ∧ 0 ≤ β k ∧ β j ≤ 8 / 25 ∧ β k ≤ 8 / 25 ∧ β k * q j k ≤ 6 / 25 ∧ ∑ m, β m * q j m = 1 ∧ ∑ m, β m * q k m = 1 ∧ ∑ m, β m * q i m < 1 := by
  obtain ⟨a1, a1'⟩ := off j k hjk
  obtain ⟨a2, a2'⟩ := off k j hjk.symm
  obtain ⟨b1, b1'⟩ := off j i hij.symm
  obtain ⟨b2, b2'⟩ := off k i hik.symm
  obtain ⟨c1, c1'⟩ := off i j hij
  obtain ⟨c2, c2'⟩ := off i k hik
  obtain ⟨z1, z1'⟩ := dg j
  obtain ⟨z2, z2'⟩ := dg k
  obtain ⟨z0, z0'⟩ := dg i
  have D0 : 0 < q j k * q k j - q j j * q k k := by
    nlinarith [mul_le_mul a1 a2 (by norm_num) (by linarith), mul_le_mul z1' z2' (by linarith) (by norm_num)]
  obtain ⟨B, hB⟩ : ∃ B, B = (q j k * (1 - q k i) - q k k * (1 - q j i)) / (q j k * q k j - q j j * q k k) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (q k j * (1 - q j i) - q j j * (1 - q k i)) / (q j k * q k j - q j j * q k k) := ⟨_, rfl⟩
  have hB' : B * (q j k * q k j - q j j * q k k) = q j k * (1 - q k i) - q k k * (1 - q j i) := by rw [hB, div_mul_cancel₀ _ D0.ne']
  have hG' : G * (q j k * q k j - q j j * q k k) = q k j * (1 - q j i) - q j j * (1 - q k i) := by rw [hG, div_mul_cancel₀ _ D0.ne']
  have e1 : q j i + q j j * B + q j k * G = 1 := mul_right_cancel₀ D0.ne' (by linear_combination q j j * hB' + q j k * hG')
  have e2 : q k i + q k j * B + q k k * G = 1 := mul_right_cancel₀ D0.ne' (by linear_combination q k j * hB' + q k k * hG')
  have B0 : 0 ≤ B := by
    rw [hB]; refine div_nonneg ?_ D0.le
    nlinarith [mul_le_mul a1 (by linarith : 9 / 50 ≤ 1 - q k i) (by norm_num) (by linarith), mul_le_mul z2' (by linarith : 1 - q j i ≤ 6 / 25) (by linarith) (by norm_num)]
  have G0 : 0 ≤ G := by
    rw [hG]; refine div_nonneg ?_ D0.le
    nlinarith [mul_le_mul a2 (by linarith : 9 / 50 ≤ 1 - q j i) (by norm_num) (by linarith), mul_le_mul z1' (by linarith : 1 - q k i ≤ 6 / 25) (by linarith) (by norm_num)]
  have G1 : G * q j k ≤ 6 / 25 := by nlinarith [mul_nonneg (by linarith : 0 ≤ q j j) B0]
  have B1 : B * q k j ≤ 6 / 25 := by nlinarith [mul_nonneg (by linarith : 0 ≤ q k k) G0]
  have G2 : G ≤ 8 / 25 := by nlinarith [mul_le_mul_of_nonneg_left a1 G0]
  have B2 : B ≤ 8 / 25 := by nlinarith [mul_le_mul_of_nonneg_left a2 B0]
  have I : q i i + B * q i j + G * q i k < 1 := by
    nlinarith [mul_le_mul B2 c1' (by linarith) (by norm_num), mul_le_mul G2 c2' (by linarith) (by norm_num)]
  refine ⟨fun m => if m = i then 1 else if m = j then B else G, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [TwoBumps.sum3 _ hij hjk hik, ite_eq_left, ite_eq_right hij.symm, ite_eq_right hik.symm, ite_eq_right hjk.symm]
  · exact B0
  · exact G0
  · exact B2
  · exact G2
  · exact G1
  · linear_combination e1
  · linear_combination e2
  · linear_combination I

/-- The planes of the two triangles are almost parallel. -/
theorem box_heights (q : Fin 3 → Fin 3 → ℝ) (off : ∀ a b, a ≠ b → 19 / 25 ≤ q a b ∧ q a b ≤ 41 / 50) (dg : ∀ a, 1 / 4 ≤ q a a ∧ q a a ≤ 31 / 100)
    (R : Fin 3 → ℝ) (hR : ∀ a, R a = ∑ m, q a m - 1) (E : ℝ) (E0 : 0 ≤ E) (E1 : E ≤ 3 / 200) (RE : ∀ a b, |R a - R b| ≤ 7 / 4 * E) :
    ∃ H : Fin 3 → ℝ, (∀ a, ∑ m, H m * q a m = 1) ∧ ∃ B : ℝ, 0 < B ∧ B < 1 ∧ ∀ a, H a ≤ B ∧ B - 9 / 2 * E * B ≤ H a := by
  have det : (Matrix.of q).det ≠ 0 := by
    have h : ∀ a b, a ≠ b → ∀ c e, c ≠ e → 0 ≤ q a b * q c e := fun a b h c e h' => mul_nonneg (by linarith [(off a b h).1]) (by linarith [(off c e h').1])
    have m3 : ∀ a b c : ℝ, 19 / 25 ≤ a → 19 / 25 ≤ b → 19 / 25 ≤ c → 19 / 25 * (19 / 25) * (19 / 25) ≤ a * b * c := fun a b c ha hb hc =>
      mul_le_mul (mul_le_mul ha hb (by norm_num) (by linarith)) hc (by norm_num) (mul_nonneg (by linarith) (by linarith))
    have n3 : ∀ z a b : ℝ, z ≤ 31 / 100 → 0 ≤ a → a ≤ 41 / 50 → 0 ≤ b → b ≤ 41 / 50 → z * a * b ≤ 31 / 100 * (41 / 50) * (41 / 50) := fun z a b hz a0 ha b0 hb => by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul hz (mul_le_mul ha hb b0 (by norm_num)) (mul_nonneg a0 b0) (by norm_num)
    have o : ∀ a b, a ≠ b → 19 / 25 ≤ q a b ∧ q a b ≤ 41 / 50 ∧ 0 ≤ q a b := fun a b h => ⟨(off a b h).1, (off a b h).2, by linarith [(off a b h).1]⟩
    have o01 := o 0 1 (by decide)
    have o02 := o 0 2 (by decide)
    have o10 := o 1 0 (by decide)
    have o12 := o 1 2 (by decide)
    have o20 := o 2 0 (by decide)
    have o21 := o 2 1 (by decide)
    have t1 := m3 _ _ _ o01.1 o12.1 o20.1
    have t2 := m3 _ _ _ o02.1 o10.1 o21.1
    have s0 := n3 _ _ _ (dg 0).2 o12.2.2 o12.2.1 o21.2.2 o21.2.1
    have s1 := n3 _ _ _ (dg 1).2 o02.2.2 o02.2.1 o20.2.2 o20.2.1
    have s2 := n3 _ _ _ (dg 2).2 o01.2.2 o01.2.1 o10.2.2 o10.2.1
    have d3 : 0 ≤ q 0 0 * q 1 1 * q 2 2 := mul_nonneg (mul_nonneg (by linarith [(dg 0).1]) (by linarith [(dg 1).1])) (by linarith [(dg 2).1])
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply]
    refine ne_of_gt ?_
    linarith
  obtain ⟨H, hH⟩ : ∃ H : Fin 3 → ℝ, ∀ a, ∑ m, H m * q a m = 1 := by
    refine ⟨((Matrix.of q).det)⁻¹ • Matrix.cramer (Matrix.of q) 1, fun a => ?_⟩
    have := congrFun (Matrix.mulVec_cramer (Matrix.of q) 1) a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at this
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    simp only [mul_comm (Matrix.cramer _ _ _), this, inv_mul_cancel₀ det]
  refine ⟨H, hH, ?_⟩
  obtain ⟨j, -, jmax⟩ := exists_max_image univ H univ_nonempty
  obtain ⟨k, -, kmin⟩ := exists_min_image univ H univ_nonempty
  obtain ⟨m, -, mmax⟩ := exists_max_image univ (fun a => |H a|) univ_nonempty
  obtain ⟨A, hA⟩ : ∃ A, A = |H m| := ⟨_, rfl⟩
  have A0 : 0 < A := by
    rcases (abs_nonneg (H m)).eq_or_lt with h | h
    · have z : ∀ a, H a = 0 := fun a => abs_nonpos_iff.1 ((mmax a (mem_univ _)).trans h.symm.le)
      have := hH 0
      simp [z] at this
    · exact hA ▸ h
  have osc : H j - H k ≤ 9 / 2 * E * A := by
    by_cases hjk : j = k
    · rw [hjk, sub_self]; positivity
    have third : ∀ j k : Fin 3, j ≠ k → ∃ i, i ≠ j ∧ i ≠ k := by decide
    obtain ⟨i, hij, hik⟩ := third j k hjk
    have sj := hH j
    have sk := hH k
    rw [TwoBumps.sum3 _ hij hjk hik] at sj sk
    have id : (q k j - q j j) * (H j - H k) = (R j - R k) * H k + (q j i - q k i) * (H i - H k) := by
      rw [hR, hR, TwoBumps.sum3 (q j) hij hjk hik, TwoBumps.sum3 (q k) hij hjk hik]; linear_combination sk - sj
    have a1 : (R j - R k) * H k ≤ 7 / 4 * E * A := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul (RE j k) (hA ▸ mmax k (mem_univ _)) (abs_nonneg _) (by positivity)
    have i0 : 0 ≤ H i - H k := sub_nonneg.2 (kmin i (mem_univ _))
    have a2 : (q j i - q k i) * (H i - H k) ≤ 3 / 50 * (H j - H k) :=
      mul_le_mul (by linarith [(off j i hij.symm).2, (off k i hik.symm).1]) (by linarith [jmax i (mem_univ _)]) i0 (by norm_num)
    have a3 : 9 / 20 * (H j - H k) ≤ (q k j - q j j) * (H j - H k) :=
      mul_le_mul_of_nonneg_right (by linarith [(off k j (Ne.symm hjk)).1, (dg j).2]) (sub_nonneg.2 (jmax k (mem_univ _)))
    nlinarith [mul_nonneg E0 A0.le]
  have small : 9 / 2 * E * A ≤ 7 / 100 * A := mul_le_mul_of_nonneg_right (by linarith) A0.le
  have pos : 0 < H m := by
    by_contra h
    have e : H m = -A := by rw [hA, abs_of_nonpos (not_lt.1 h), neg_neg]
    have neg : ∀ a, H a ≤ 0 := fun a => by linarith [jmax a (mem_univ _), kmin m (mem_univ _)]
    have := hH 0
    have le : ∑ m, H m * q 0 m ≤ 0 := Finset.sum_nonpos fun b _ => mul_nonpos_of_nonpos_of_nonneg (neg b) (by
      by_cases hb : (0 : Fin 3) = b
      · subst hb; linarith [(dg 0).1]
      · linarith [(off 0 b hb).1])
    linarith
  have Am : H j = A := by
    rw [hA, abs_of_pos pos]
    exact le_antisymm ((le_abs_self _).trans ((mmax j (mem_univ _)).trans (abs_of_pos pos).le)) (jmax m (mem_univ _))
  refine ⟨A, A0, ?_, fun a => ⟨Am ▸ jmax a (mem_univ _), by linarith [kmin a (mem_univ _)]⟩⟩
  have low : ∀ a, 93 / 100 * A ≤ H a := fun a => by linarith [kmin a (mem_univ _)]
  have n : ∀ a : Fin 3, a ≠ a + 1 ∧ a + 1 ≠ a + 2 ∧ a ≠ a + 2 := by decide
  obtain ⟨n1, n2, n3⟩ := n j
  have sj := hH j
  rw [TwoBumps.sum3 _ n1 n2 n3, Am] at sj
  have a1 := mul_le_mul_of_nonneg_left (dg j).1 A0.le
  have a2 := mul_le_mul (low (j + 1)) (off j _ n1).1 (by norm_num) (by linarith [low (j + 1)])
  have a3 := mul_le_mul (low (j + 2)) (off j _ n3).1 (by norm_num) (by linarith [low (j + 2)])
  linarith

theorem _root_.MinimalityExtra.rightAngledSolidInABoxWithSimilarRowGapsIsRupert : RightAngledSolidInABoxWithSimilarRowGapsIsRupert := by
  intro p q ℓ ℓ0 hp x hx hf hs off dg i j k hij hjk hik o1 o2 o3 gap t t0 ts
  by_contra hN
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, ∀ a, c a = q a a / (∑ m, q a m - 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin 3 → ℝ, ∀ a, S a = ∑ m, q a m - q a a - 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin 3 → ℝ, ∀ a, d a = |q a (a + 1) - q a (a + 2)| := ⟨_, fun _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin 3 → ℝ, ∀ a, R a = ∑ m, q a m - 1 := ⟨_, fun _ => rfl⟩
  have li := independent_of_lengths (L := fun _ => ℓ) (fun _ => ℓ0) hp
  have ho : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0 := fun l m h => by rw [hp, ite_eq_right h]
  obtain ⟨-, nest, rest⟩ := equalLengthSolidThatIsNotRupertHasNestedRows p q ℓ ℓ0 hp x hx hf hs t t0 ts hN c S d hc hS hd
  have q1 : ∀ a b, a ≠ b → q a b < 1 := fun a b h => by linarith [(off a b h).2]
  obtain ⟨spread, -⟩ := rest q1
  -- the bounds for the box
  have mem : ∀ a : Fin 3, a = i ∨ a = j ∨ a = k := by
    have : ∀ a i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → a = i ∨ a = j ∨ a = k := by decide
    exact fun a => this a i j k hij hjk hik
  have dval : ∀ a b e : Fin 3, a ≠ b → b ≠ e → a ≠ e → q a b < q a e → d a = q a e - q a b := fun a b e h1 h2 h3 h => by
    rw [hd]
    have cases : ∀ a b e : Fin 3, a ≠ b → b ≠ e → a ≠ e → (b = a + 1 ∧ e = a + 2) ∨ (e = a + 1 ∧ b = a + 2) := by decide
    rcases cases a b e h1 h2 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [abs_sub_comm, abs_of_pos (sub_pos.2 h)]
    · rw [abs_of_pos (sub_pos.2 h)]
  have di := dval i j k hij hjk hik o1
  have dj := dval j k i hjk hik.symm hij.symm o2
  have dk := dval k i j hik.symm hij hjk.symm o3
  have Sval : ∀ a b e : Fin 3, a ≠ b → b ≠ e → a ≠ e → S a = q a b + q a e - 1 := fun a b e h1 h2 h3 => by
    rw [hS, TwoBumps.sum3 _ h1 h2 h3]; ring
  have Sb : ∀ a, 13 / 25 ≤ S a ∧ S a ≤ 16 / 25 := fun a => by
    have n : ∀ a : Fin 3, a ≠ a + 1 ∧ a + 1 ≠ a + 2 ∧ a ≠ a + 2 := by decide
    obtain ⟨n1, n2, n3⟩ := n a
    rw [Sval a _ _ n1 n2 n3]
    have := off a _ n1
    have := off a _ n3
    constructor <;> linarith
  have dpos : ∀ a, 0 < d a := fun a => by
    rcases mem a with rfl | rfl | rfl
    · rw [di]; linarith
    · rw [dj]; linarith
    · rw [dk]; linarith
  have d6 : ∀ a, d a ≤ 3 / 50 := fun a => by
    have n : ∀ a : Fin 3, a ≠ a + 1 ∧ a ≠ a + 2 := by decide
    have h1 := off a _ (n a).1
    have h2 := off a _ (n a).2
    rw [hd, abs_le]; constructor <;> linarith
  obtain ⟨m, -, dmin⟩ := exists_min_image univ d univ_nonempty
  obtain ⟨E, hE⟩ : ∃ E, E = d m / 4 := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; linarith [dpos m]
  have E1 : E ≤ 3 / 200 := by rw [hE]; linarith [d6 m]
  have dE : ∀ a b, d a - d b ≤ E := fun a b => by
    have := gap a b m
    simp only [← hd] at this
    rw [hE]; linarith
  have R0 : ∀ a, 0 < R a := fun a => by
    have := hR a
    have := hS a
    linarith [(Sb a).1, (dg a).1]
  have cR : ∀ a, c a * R a = q a a := fun a => by rw [hc, ← hR]; exact div_mul_cancel₀ _ (R0 a).ne'
  have SR : ∀ a, R a * (1 - c a) = S a := fun a => by rw [mul_sub, mul_one, mul_comm (R a), cR, hR, hS]; ring
  have RS : ∀ a, R a = S a + q a a := fun a => by rw [hR, hS]; ring
  have cb : ∀ a, 7 / 25 ≤ c a ∧ c a ≤ 19 / 50 := fun a => by
    have h1 := Sb a
    have h2 := dg a
    have h3 := cR a
    rw [RS] at h3
    have R' := R0 a
    rw [RS] at R'
    constructor
    · refine le_of_mul_le_mul_right ?_ R'
      rw [h3]; linarith
    · refine le_of_mul_le_mul_right ?_ R'
      rw [h3]; linarith
  have Rb : ∀ a, R a ≤ 19 / 20 := fun a => by rw [RS]; linarith [(Sb a).2, (dg a).2]
  have osc_c : ∀ a b, c a - c b ≤ 47 / 100 * E := fun a b => by
    obtain ⟨l, -, cmin⟩ := exists_min_image univ c univ_nonempty
    obtain ⟨r, -, cmax⟩ := exists_max_image univ c univ_nonempty
    have h := spread l r (fun a => cmin a (mem_univ _)) (fun a => cmax a (mem_univ _)) (3 / 50) E d6 (by norm_num) dE
    have m1 := (cb l).1
    have Δ : 1 - ∑ a, c a ≤ 4 / 25 := by
      rw [Fin.sum_univ_three]; linarith [(cb 0).1, (cb 1).1, (cb 2).1]
    have i1 : 0 ≤ 1 - c l := by linarith [(cb l).2]
    have rhs : (1 - ∑ a, c a) * (1 - c l) * E ≤ 4 / 25 * (18 / 25) * E :=
      mul_le_mul_of_nonneg_right (mul_le_mul Δ (by linarith) i1 (by norm_num)) E0.le
    have δ0 : 0 ≤ c r - c l := sub_nonneg.2 (cmin r (mem_univ _))
    have lhs : (c r - c l) * (7 / 25) * (1 - 3 / 50) ^ 2 ≤ (c r - c l) * c l * (1 - 3 / 50) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m1 δ0) (sq_nonneg _)
    linarith [cmax a (mem_univ _), cmin b (mem_univ _)]
  have osc_S : ∀ a b, |S a - S b| * (47 / 50) ≤ S a * E := fun a b => by
    have h := nest a b
    have Sa : 0 < S a := by linarith [(Sb a).1]
    have : |S a * d b - S b * d a| ≤ S a * E + 3 / 50 * |S a - S b| := by
      have da : |d a| ≤ 3 / 50 := by rw [abs_of_pos (dpos a)]; exact d6 a
      calc |S a * d b - S b * d a| = |S a * (d b - d a) + d a * (S a - S b)| := by congr 1; ring
        _ ≤ |S a * (d b - d a)| + |d a * (S a - S b)| := abs_add_le _ _
        _ = S a * |d b - d a| + |d a| * |S a - S b| := by rw [abs_mul, abs_mul, abs_of_pos Sa]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [dE a b], dE b a⟩) Sa.le) (mul_le_mul_of_nonneg_right da (abs_nonneg _))
    linarith
  have osc_R : ∀ a b, |R a - R b| ≤ 7 / 4 * E := fun a b => by
    have one : ∀ a b, R a - R b ≤ 7 / 4 * E := fun a b => by
      have e : (R a - R b) * (1 - c a) = (S a - S b) + R b * (c a - c b) := by rw [← SR a, ← SR b]; ring
      have h1 : S a - S b ≤ S a * E / (47 / 50) := by
        rw [le_div_iff₀ (by norm_num)]
        exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by norm_num)).trans (osc_S a b)
      have h2 : S a ≤ 19 / 20 * (1 - c a) := by rw [← SR a]; exact mul_le_mul_of_nonneg_right (Rb a) (by linarith [(cb a).2])
      have h3 : R b * (c a - c b) ≤ 19 / 20 * (47 / 100 * E) :=
        (mul_le_mul_of_nonneg_left (osc_c a b) (R0 b).le).trans (mul_le_mul_of_nonneg_right (Rb b) (by positivity))
      have h4 := mul_le_mul_of_nonneg_right h2 E0.le
      have c2 := (cb a).2
      refine le_of_mul_le_mul_right ?_ (by linarith : 0 < 1 - c a)
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left c2 E0.le]
    exact abs_le.2 ⟨by linarith [one b a], one a b⟩
  obtain ⟨H, hH, B, B0, B1, HB⟩ := box_heights q off dg R hR E E0.le E1 osc_R
  have H1 : ∀ l, H l < 1 ∧ ∑ m, H m * q l m = 1 := fun l => ⟨(HB l).1.trans_lt B1, hH l⟩
  -- the normals
  obtain ⟨bi, bi1, bij0, bik0, bij1, bik1, bik2, ei1, ei2, ei3⟩ := box_row q off dg hij hjk hik
  obtain ⟨bj, bj1, bjk0, bji0, bjk1, bji1, bji2, ej1, ej2, ej3⟩ := box_row q off dg hjk hik.symm hij.symm
  obtain ⟨bk, bk1, bki0, bkj0, bki1, bkj1, bkj2, ek1, ek2, ek3⟩ := box_row q off dg hik.symm hij hjk.symm
  -- the order of two components of a normal
  have larger : ∀ (i j k : Fin 3) (β : Fin 3 → ℝ), i ≠ j → j ≠ k → i ≠ k → q j k < q j i → q k i < q k j → 0 ≤ β k → β k ≤ 8 / 25 → β i = 1 →
      ∑ m, β m * q j m = 1 → ∑ m, β m * q k m = 1 → β k < β j := by
    intro i j k β hij hjk hik o2 o3 g0 g1 b1 e1 e2
    rw [TwoBumps.sum3 _ hij hjk hik, b1] at e1 e2
    have id : (q k j - q j j) * (β j - β k) = (q j i - q k i) * (1 - β k) + (R j - R k) * β k := by
      rw [hR, hR, TwoBumps.sum3 (q j) hij hjk hik, TwoBumps.sum3 (q k) hij hjk hik]; linear_combination e2 - e1
    have dj' := dval j k i hjk hik.symm hij.symm o2
    have dk' := dval k i j hik.symm hij hjk.symm o3
    have Sj := Sval j k i hjk hik.symm hij.symm
    have Sk := Sval k i j hik.symm hij hjk.symm
    have e3 : q j i - q k i = (S j - S k + d j + d k) / 2 := by linarith
    have s1 : -(7 / 10 * E) ≤ S j - S k := by
      have h1 := osc_S k j
      have h2 := mul_le_mul_of_nonneg_right (Sb k).2 E0.le
      have h3 := mul_le_mul_of_nonneg_right (le_abs_self (S k - S j)) (by norm_num : (0 : ℝ) ≤ 47 / 50)
      linarith
    have dm : ∀ a, 4 * E ≤ d a := fun a => by rw [hE]; linarith [dmin a (mem_univ _)]
    have a1 : 3 * E ≤ q j i - q k i := by linarith [dm j, dm k]
    have a2 : 3 * E * (17 / 25) ≤ (q j i - q k i) * (1 - β k) := mul_le_mul a1 (by linarith) (by norm_num) (by linarith)
    have a3 : -(7 / 4 * E * (8 / 25)) ≤ (R j - R k) * β k := by
      have h1 := mul_le_mul_of_nonneg_right (abs_le.1 (osc_R j k)).1 g0
      have h2 := mul_le_mul_of_nonneg_left g1 (by positivity : (0 : ℝ) ≤ 7 / 4 * E)
      linarith
    have pos : 0 < (q k j - q j j) * (β j - β k) := by rw [id]; linarith
    exact sub_pos.1 (pos_of_mul_pos_right pos (by linarith [(off k j hjk.symm).1, (dg j).2]))
  have gi := larger i j k bi hij hjk hik o2 o3 bik0 bik1 bi1 ei1 ei2
  have gj := larger j k i bj hjk hik.symm hij.symm o3 o1 bji0 bji1 bj1 ej1 ej2
  have gk := larger k i j bk hik.symm hij hjk.symm o1 o2 bkj0 bkj1 bk1 ek1 ek2
  obtain ⟨b, hbi, hbj, hbk⟩ : ∃ b : Fin 3 → Fin 3 → ℝ, b i = bi ∧ b j = bj ∧ b k = bk :=
    ⟨fun a => if a = i then bi else if a = j then bj else bk, by simp, by simp [hij.symm], by simp [hik.symm, hjk.symm]⟩
  have pos : ∀ a b, 0 < q a b := fun a b => by
    by_cases h : a = b
    · subst h; linarith [(dg a).1]
    · linarith [(off a b h).1]
  have face : HasFacesAroundTheTip q b c := by
    refine ⟨pos, fun a => by linarith [(cb a).1], fun a => by rw [← hR]; exact cR a, fun a l h => ?_, ?_, ?_, ?_⟩
    · rw [← hR]
      have := mul_le_mul (cb a).2 (Rb l) (R0 l).le (by norm_num : (0 : ℝ) ≤ 19 / 50)
      linarith [(off l a h.symm).1]
    · intro a
      rcases mem a with rfl | rfl | rfl
      · rw [hbi]; exact bi1
      · rw [hbj]; exact bj1
      · rw [hbk]; exact bk1
    · intro a l h
      have lt : ∀ y : ℝ, y ≤ 8 / 25 → y < 1 := fun y h => by linarith
      rcases mem a with rfl | rfl | rfl <;> rcases mem l with rfl | rfl | rfl <;> (try exact (h rfl).elim) <;> (first | rw [hbi] | rw [hbj] | rw [hbk])
      all_goals first
        | exact ⟨lt _ (by assumption), by assumption⟩
    · intro a
      rcases mem a with rfl | rfl | rfl
      · rw [hbi]; exact ei3
      · rw [hbj]; exact ej3
      · rw [hbk]; exact ek3
  have W : ∀ l, ‖p l‖ ^ 2 = ℓ ^ 2 := fun l => by rw [← real_inner_self_eq_norm_sq, hp, ite_eq_left rfl]
  have arrow : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → q i j < q i k → 0 ≤ b i k → b i k < b i j → RightAngledArrow q b c H (fun l => ‖p l‖ ^ 2) j k := by
    intro i j k hij hjk hik o g0 g
    have qik := off i k hik
    have qij := off i j hij
    have qjk := off j k hjk
    have k0 : 0 < q i k := by linarith
    obtain ⟨r0, hr0⟩ : ∃ r0, r0 = q i j / q i k := ⟨_, rfl⟩
    have r0q : r0 * q i k = q i j := by rw [hr0]; exact div_mul_cancel₀ _ k0.ne'
    have r01 : r0 < 1 := by rw [hr0]; exact (div_lt_one k0).2 o
    have r02 : 9 / 10 ≤ r0 := by rw [hr0, le_div_iff₀ k0]; linarith
    have Hlt : r0 * H k < H j := by
      have gap1 : 4 * E ≤ (1 - r0) * (41 / 50) := by
        have h1 : 4 * E ≤ d i := by rw [hE]; linarith [dmin i (mem_univ _)]
        rw [dval i j k hij hjk hik o] at h1
        have h2 := mul_le_mul_of_nonneg_left qik.2 (sub_nonneg.2 r01.le)
        linarith
      have h1 := (HB j).2
      have h2 := mul_le_mul_of_nonneg_left (HB k).1 (by linarith : 0 ≤ r0)
      have h3 : 9 / 2 * E < 1 - r0 := by linarith
      have h4 := mul_lt_mul_of_pos_right h3 B0
      linarith
    have ev : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → f r0 < g r0 → ∀ᶠ r in 𝓝[>] r0, f r < g r :=
      fun f g hf hg h => continuous_lt_nearby hf hg _ h
    have A := ev (fun r => r * H k) (fun _ => H j) (by fun_prop) continuous_const Hlt
    have B' := ev (fun r => r) (fun _ => 1) continuous_id continuous_const r01
    have C : ∀ᶠ r in 𝓝[>] r0, r0 < r := self_mem_nhdsWithin
    obtain ⟨r, h1, h2, h3⟩ := (A.and (B'.and C)).exists
    have rpos : 0 < r := by linarith
    have cj := cb j
    refine ⟨i, r, hij, hjk, hik, rpos, h2.le, ?_, q1 j i hij.symm, ?_, ?_, Or.inr ⟨h1, ?_⟩⟩
    · have := mul_le_mul cj.2 (by linarith : 1 - r ≤ 1) (by linarith) (by norm_num : (0 : ℝ) ≤ 19 / 50)
      linarith
    · exact (mul_le_of_le_one_left g0 h2.le).trans_lt g
    · simp only [W]
      rw [← mul_assoc]
      refine mul_lt_mul_of_pos_right ?_ (pow_pos ℓ0 2)
      have := mul_le_mul (by linarith : 9 / 10 ≤ r) qjk.1 (by norm_num) rpos.le
      linarith [(dg j).2]
    · simp only [W]
      rw [← mul_assoc]
      refine mul_lt_mul_of_pos_right ?_ (pow_pos ℓ0 2)
      rw [← r0q]; exact mul_lt_mul_of_pos_right h3 k0
  let σ : Fin 3 → Fin 3 := fun a => if a = i then j else if a = j then k else i
  refine hN (IsLocallyRupert.isRupert (rightAngledSolidWithACycleOfArrowsIsLocallyRupert p q b c H t univ σ li face H1 ho t0 ts ⟨i, mem_univ _⟩ (fun _ _ => mem_univ _) fun a _ => ?_))
  rcases mem a with rfl | rfl | rfl
  · have e : σ a = j := by simp [σ]
    rw [e]; exact arrow k a j hik.symm hij hjk.symm o3 (by rw [hbk]; exact bkj0) (by rw [hbk]; exact gk)
  · have e : σ a = k := by simp [σ, hij.symm]
    rw [e]; exact arrow i a k hij hjk hik o1 (by rw [hbi]; exact bik0) (by rw [hbi]; exact gi)
  · have e : σ a = i := by simp [σ, hik.symm, hjk.symm]
    rw [e]; exact arrow j a i hjk hik.symm hij.symm o2 (by rw [hbj]; exact bji0) (by rw [hbj]; exact gj)

/-- A solid on three perpendicular edges of the same length `ℓ` is Rupert if the solid with the same coordinates on the unit vectors is. -/
theorem isRupert_of_standard {p : Fin 3 → ℝ³} {ℓ d x : ℝ} {t : Fin 3 → ℝ} (ℓ0 : 0 < ℓ) (hp : ∀ a b, ⟪p a, p b⟫ = if a = b then ℓ ^ 2 else 0) {A : Fin 3 → ℝ³} {T : ℝ³}
    (r0 : A 0 = d • p 0 + x • p 1 + x • p 2) (r1 : A 1 = x • p 0 + d • p 1 + x • p 2) (r2 : A 2 = x • p 0 + x • p 1 + d • p 2) (tip : T = t 0 • p 0 + t 1 • p 1 + t 2 • p 2)
    (h : IsRupert ({!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[d, x, x], !₂[x, d, x], !₂[x, x, d], !₂[t 0, t 1, t 2]} : Finset ℝ³)) :
    IsRupert ({T, p 0, p 1, p 2} ∪ Finset.univ.image A) := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M = Matrix.of fun i l => p l i / ℓ := ⟨_, rfl⟩
  have orth : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext a b
    have h := hp a b
    rw [PiLp.inner_apply, Fin.sum_univ_three] at h
    simp only [RCLike.inner_apply, conj_trivial] at h
    have e : (M.transpose * M) a b = (p a 0 * p b 0 + p a 1 * p b 1 + p a 2 * p b 2) / ℓ ^ 2 := by
      simp [hM, Matrix.mul_apply, Fin.sum_univ_three]; ring
    have h' : p a 0 * p b 0 + p a 1 * p b 1 + p a 2 * p b 2 = if a = b then ℓ ^ 2 else 0 := by rw [← h]; ring
    change (M.transpose * M) a b = _
    rw [e, h', Matrix.one_apply]
    split
    · exact div_self (pow_ne_zero 2 ℓ0.ne')
    · exact zero_div _
  have app : ∀ v : ℝ³, ℓ • M.toEuclideanLin v = v 0 • p 0 + v 1 • p 1 + v 2 • p 2 := fun v => by
    ext i
    simp [hM, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    field_simp
  have v3 : ∀ a b c : ℝ, ℓ • M.toEuclideanLin !₂[a, b, c] = a • p 0 + b • p 1 + c • p 2 := fun a b c => app _
  have g := Noperts.isRupert_image_similarity 0 ℓ ℓ0 M orth _ h
  simp only [Finset.image_insert, Finset.image_singleton, zero_add, v3, one_smul, zero_smul, add_zero] at g
  have img : Finset.univ.image A = {A 0, A 1, A 2} := by
    have h3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [h3]; simp only [Finset.image_insert, Finset.image_singleton]
  rw [img, r0, r1, r2, tip]
  refine Eq.subst (motive := fun V => IsRupert V) ?_ g
  ext w
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem _root_.MinimalityExtra.rightAngledSolidWithCyclicCoordinatesThatIsNotRupertIsInTheSymmetricFamily : RightAngledSolidWithCyclicCoordinatesThatIsNotRupertIsInTheSymmetricFamily := by
  intro p q L Lpos hp x hx hf hs c1 c2 c3 c4 t t0 ts hN
  have fam : ¬ ((∃ a b, L a ≠ L b) ∨ (∃ a b, q a a ≠ q b b) ∨ q 0 1 ≠ q 1 0) := fun h =>
    hN (rightAngledSolidWithCyclicCoordinatesOutsideTheFamilyIsRupert p q L Lpos hp x hx hf hs c1 c2 c3 c4 h t t0 ts)
  simp only [not_or, not_exists, not_ne_iff] at fam
  obtain ⟨hL, hd, h10⟩ := fam
  have e12 : q 1 2 = q 0 1 := c1.symm
  have e20 : q 2 0 = q 0 1 := by rw [← c2, e12]
  have e10 : q 1 0 = q 0 1 := h10.symm
  have e21 : q 2 1 = q 0 1 := by rw [← c3, e10]
  have e02 : q 0 2 = q 0 1 := by rw [← c4, e21]
  have off : ∀ a b, a ≠ b → q a b = q 0 1 := fun a b h => by
    have six : ∀ a b : Fin 3, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by decide
    rcases six a b h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, e02, e10, e12, e20, e21]
  have F := TwoBumps.faces_of_type hx hf hs
  have d0 : 0 < q 0 0 := F.pos _ _
  have dx : q 0 0 < q 0 1 := by
    have h := F.low 0 1 (by decide)
    have e : TwoBumps.height q 1 = TwoBumps.height q 0 := by
      unfold TwoBumps.height; rw [hd 1 0, e10, e12, e02]; ring
    rw [e, e10, mul_comm] at h
    exact lt_of_mul_lt_mul_left h (F.up 0).le
  have std : ¬ IsRupert ({!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[q 0 0, q 0 1, q 0 1], !₂[q 0 1, q 0 0, q 0 1],
      !₂[q 0 1, q 0 1, q 0 0], !₂[t 0, t 1, t 2]} : Finset ℝ³) := fun h => hN (by
    refine isRupert_of_standard (Lpos 0) (fun a b => by rw [hp, hL a 0]) ?_ ?_ ?_ (Fin.sum_univ_three _) h
    · rw [Fin.sum_univ_three, e02]
    · rw [Fin.sum_univ_three, e10, e12, hd 1 0]
    · rw [Fin.sum_univ_three, e20, e21, hd 2 0])
  have T := nopertOverSixSymmetricVerticesIsSymmetric (q 0 0) (q 0 1) !₂[t 0, t 1, t 2] d0 dx
    (fun i => by fin_cases i <;> exact t0 _) (by rw [Fin.sum_univ_three] at ts; exact ts) std
  obtain ⟨T1, T2, T3, T4⟩ := T
  have u1 : t 0 = t 1 := T1
  have u2 : t 1 = t 2 := T2
  refine ⟨fun a b => by rw [hL a b], hd, off, fun a b => ?_, T3, T4⟩
  fin_cases a <;> fin_cases b <;> simp [u1, u2]

end CyclicArrows

namespace CyclicArrowsExample

/-- The three vertices on the axes. -/
noncomputable def p (l : Fin 3) : ℝ³ := EuclideanSpace.single l 1
/-- A point of the box with the gaps 0.010, 0.011, 0.012 in the three rows. -/
noncomputable def q : Fin 3 → Fin 3 → ℝ := ![![7 / 25, 157 / 200, 159 / 200], ![199 / 250, 7 / 25, 157 / 200], ![157 / 200, 797 / 1000, 7 / 25]]
/-- The seven points. -/
noncomputable def x : Fin 7 → ℝ³ := ![p 0, p 1, p 2, ∑ m, q 0 m • p m, ∑ m, q 1 m • p m, ∑ m, q 2 m • p m, 0]
/-- The coordinates of the seven points. -/
noncomputable def co : Fin 7 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], q 0, q 1, q 2, ![0, 0, 0]]

theorem hp (a b : Fin 3) : ⟪p a, p b⟫ = if a = b then (1 : ℝ) ^ 2 else 0 := by
  simp [p, EuclideanSpace.inner_single_left, PiLp.single_apply]

theorem normal_x (n : Fin 3 → ℝ) (r : Fin 7) : ⟪WithLp.toLp 2 n, x r⟫ = n 0 * co r 0 + n 1 * co r 1 + n 2 * co r 2 := by
  have h : ∀ l, ⟪WithLp.toLp 2 n, p l⟫ = n l := fun l => by simp [p, EuclideanSpace.inner_single_right]
  fin_cases r <;> simp [x, co, h, inner_add_right, real_inner_smul_right, Fin.sum_univ_three] <;> ring

theorem faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, MinimalityExtra.IsOuterNormal x t m := by
  have check : ∀ (t : Finset (Fin 7)) (n : Fin 3 → ℝ) (H : ℝ), (∀ r ∈ t, n 0 * co r 0 + n 1 * co r 1 + n 2 * co r 2 = H) → (∀ r ∉ t, n 0 * co r 0 + n 1 * co r 1 + n 2 * co r 2 < H) →
      ∃ m, MinimalityExtra.IsOuterNormal x t m := fun t n H on off =>
    ⟨WithLp.toLp 2 n, fun a ha b => by
      simp only [normal_x]
      exact ⟨fun hb => (on b hb).trans (on a ha).symm, fun hb => (off b hb).trans_eq (on a ha).symm⟩⟩
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine check _ ![-1, 0, 0] 0 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q]
  · refine check _ ![0, -1, 0] 0 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q]
  · refine check _ ![0, 0, -1] 0 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q]
  · refine check _ ![-29 / 43, 14 / 43, 14 / 43] (14 / 43) ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![40 / 123, -83 / 123, 40 / 123] (40 / 123) ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![140 / 431, 140 / 431, -291 / 431] (140 / 431) ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![1, 22331 / 109449, 102388 / 547245] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![20237 / 109135, 1, 22387 / 109135] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![22275 / 109292, 5149 / 27323, 1] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num

theorem signs : ∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, MinimalityExtra.IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫ := by
  intro t ht m hm i hi
  have x6 : x 6 = 0 := rfl
  have xA : ∀ l : Fin 3, ⟪m, ∑ n, q l n • p n⟫ = q l 0 * ⟪m, x 0⟫ + q l 1 * ⟪m, x 1⟫ + q l 2 * ⟪m, x 2⟫ := fun l => by
    simp only [Fin.sum_univ_three, inner_add_right, real_inner_smul_right]
    rfl
  have x3 : ⟪m, x 3⟫ = _ := xA 0
  have x4 : ⟪m, x 4⟫ = _ := xA 1
  have x5 : ⟪m, x 5⟫ = _ := xA 2
  simp only [q, Matrix.cons_val] at x3 x4 x5
  rw [x6, sub_zero]
  simp only [mem_insert, mem_singleton] at ht hi
  rcases ht with rfl | rfl | rfl
  · have h4 := (hm 0 (by decide) 4).1 (by decide)
    have h5 := (hm 0 (by decide) 5).1 (by decide)
    have h6 := (hm 0 (by decide) 6).2 (by decide)
    rw [x6, inner_zero_right] at h6
    rcases hi with rfl | rfl | rfl <;> linarith
  · have h3 := (hm 1 (by decide) 3).1 (by decide)
    have h5 := (hm 1 (by decide) 5).1 (by decide)
    have h6 := (hm 1 (by decide) 6).2 (by decide)
    rw [x6, inner_zero_right] at h6
    rcases hi with rfl | rfl | rfl <;> linarith
  · have h3 := (hm 2 (by decide) 3).1 (by decide)
    have h4 := (hm 2 (by decide) 4).1 (by decide)
    have h6 := (hm 2 (by decide) 6).2 (by decide)
    rw [x6, inner_zero_right] at h6
    rcases hi with rfl | rfl | rfl <;> linarith

/-- The hypotheses of the box theorem can hold. -/
theorem isRupert : IsRupert ({∑ l : Fin 3, (0 : ℝ) • p l, p 0, p 1, p 2} ∪ univ.image fun l => ∑ m, q l m • p m) := by
  have g : ∀ a : Fin 3, |q a (a + 1) - q a (a + 2)| = ![1 / 100, 11 / 1000, 3 / 250] a := fun a => by
    have e : (2 : Fin 3) + 1 = 0 ∧ (2 : Fin 3) + 2 = 1 ∧ (1 : Fin 3) + 2 = 0 ∧ (1 : Fin 3) + 1 = 2 := by decide
    fin_cases a <;> simp [q, e] <;> norm_num [abs_of_pos, abs_of_neg]
  refine MinimalityExtra.rightAngledSolidInABoxWithSimilarRowGapsIsRupert p q 1 one_pos hp x rfl faces signs (fun a b h => ?_) (fun a => ?_)
    0 1 2 (by decide) (by decide) (by decide) (by norm_num [q]) (by norm_num [q]) (by norm_num [q]) (fun a b c => ?_) (fun _ => 0) (fun _ => le_rfl) (by simp)
  · fin_cases a <;> fin_cases b <;> first | exact (h rfl).elim | norm_num [q]
  · fin_cases a <;> norm_num [q]
  · rw [g, g, g]; fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num

/-- The hypotheses of the theorem on chiral coordinates can hold. -/
example : IsLocallyRupert ({∑ l : Fin 3, (0 : ℝ) • p l, p 0, p 1, p 2} ∪ univ.image fun l => ∑ m, (![![2 / 7, 11 / 14, 4 / 5], ![4 / 5, 2 / 7, 11 / 14], ![11 / 14, 4 / 5, 2 / 7]] : Fin 3 → Fin 3 → ℝ) l m • p m) :=
  MinimalityExtra.rightAngledSolidWithEqualLengthsAndChiralCoordinatesIsLocallyRupert p (2 / 7) (11 / 14) (4 / 5) (fun _ => 0)
    (CyclicArrows.independent_of_lengths (L := fun _ => 1) (fun _ => one_pos) hp) (fun l m h => by rw [hp, ite_eq_right h])
    (fun l m => by simp [p]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ => le_rfl) (by simp)

end CyclicArrowsExample
