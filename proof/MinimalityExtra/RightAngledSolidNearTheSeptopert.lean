module

public import MinimalityExtra
public import MinimalityExtra.ContactSlide
public import MinimalityExtra.OppositeTilts
public import MinimalityExtra.RightAngledSolidCycles
public import MinimalityExtra.RightAngledSolidNearTheSeptopertNumbers

/-!
# Right-angled solids with equal lengths near the Septopert

* `faces_of_box`: What the comparison of two bumps needs, from the bounds for the coordinates.
* `compare`: If the solid is not Rupert, then two rows cannot be compared at the two views.
* `isRupert_of_extreme`: The passage for the two rows with the extreme twists.
* `equalLengthSolidNearTheSeptopertIsRupertOrSymmetric`: The theorem.
* `example_isRupert`: An example that is not symmetric.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Matrix Filter

namespace EqualLengthBox

open MinimalityExtra SlideCore

/-! ## The comparison of two rows -/

/-- Each coordinate is within `1 / 100` of its value for the Septopert. -/
structure Box (q : Fin 3 → Fin 3 → ℝ) : Prop where
  diag : ∀ a, |q a a - 2 / 7| ≤ 1 / 100
  off : ∀ a b, a ≠ b → |q a b - 11 / 14| ≤ 1 / 100

/-- Two linear equations with positive solutions. -/
theorem exists_weights {z y y' w r r' : ℝ} (hz : |z - 2 / 7| ≤ 1 / 100) (hw : |w - 2 / 7| ≤ 1 / 100) (hy : |y - 11 / 14| ≤ 1 / 100) (hy' : |y' - 11 / 14| ≤ 1 / 100)
    (hr : |r - 11 / 14| ≤ 1 / 100) (hr' : |r' - 11 / 14| ≤ 1 / 100) : ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u < 3 / 10 ∧ v < 3 / 10 ∧ u * z + r + v * y = 1 ∧ u * y' + r' + v * w = 1 := by
  rw [abs_le] at *
  have D : 45 / 100 < y * y' - z * w := by nlinarith
  have D0 : 0 < y * y' - z * w := by linarith
  refine ⟨((1 - r') * y - (1 - r) * w) / (y * y' - z * w), ((1 - r) * y' - (1 - r') * z) / (y * y' - z * w), div_pos ?_ D0, div_pos ?_ D0, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · rw [div_lt_iff₀ D0]; nlinarith
  · rw [div_lt_iff₀ D0]; nlinarith
  · obtain ⟨W, hW⟩ : ∃ W, W = y * y' - z * w := ⟨_, rfl⟩
    rw [← hW] at D0 ⊢
    field_simp; rw [hW]; ring
  · obtain ⟨W, hW⟩ : ∃ W, W = y * y' - z * w := ⟨_, rfl⟩
    rw [← hW] at D0 ⊢
    field_simp; rw [hW]; ring

theorem faces_of_box {q : Fin 3 → Fin 3 → ℝ} (B : Box q) : TwoBumps.Faces q := by
  have dg : ∀ a, 275 / 1000 < q a a ∧ q a a < 296 / 1000 := fun a => by
    have := abs_le.1 (B.diag a); constructor <;> linarith
  have of : ∀ a b, a ≠ b → 775 / 1000 < q a b ∧ q a b < 796 / 1000 := fun a b h => by
    have := abs_le.1 (B.off a b h); constructor <;> linarith
  have ex : ∀ a : Fin 3, ∃ b c, a ≠ b ∧ b ≠ c ∧ a ≠ c := by decide
  have ht : ∀ a, 825 / 1000 < TwoBumps.height q a ∧ TwoBumps.height q a < 888 / 1000 := fun a => by
    obtain ⟨b, c, h1, h2, h3⟩ := ex a
    rw [TwoBumps.height_eq q a h1 h2 h3]
    have := dg a; have := of a b h1; have := of a c h3
    constructor <;> linarith
  refine ⟨fun l m => ?_, fun a => by linarith [ht a], fun a l h => ?_, fun a => ?_⟩
  · by_cases h : l = m
    · subst h; linarith [dg l]
    · linarith [of l m h]
  · have := dg a; have := of l a h; have := ht a; have := ht l
    nlinarith
  · obtain ⟨b, c, h1, h2, h3⟩ := ex a
    obtain ⟨u, v, u0, v0, u1, v1, e1, e2⟩ := exists_weights (B.diag b) (B.diag c) (B.off b c h2) (B.off c b h2.symm) (B.off b a h1.symm) (B.off c a h3.symm)
    refine ⟨fun m => if m = a then 1 else if m = b then u else v, by simp, fun m => ?_, fun l hl => ?_, ?_⟩
    · dsimp only; split_ifs <;> first | exact one_pos | assumption
    · rw [TwoBumps.sum3 _ h1 h2 h3]
      simp only [h1.symm, h3.symm, h2.symm, ite_true, ite_false]
      have : l = b ∨ l = c := (DistortedTriangle.eq_or_of_distinct h1 h2 h3 l).resolve_left hl
      rcases this with rfl | rfl <;> linarith
    · rw [TwoBumps.sum3 _ h1 h2 h3]
      simp only [h1.symm, h3.symm, h2.symm, ite_true, ite_false]
      have := dg a; have := of a b h1; have := of a c h3
      nlinarith

/-- Half the sum of the two entries off the diagonal. -/
noncomputable def mid (q : Fin 3 → Fin 3 → ℝ) (a : Fin 3) : ℝ := (q a (a + 1) + q a (a + 2)) / 2
/-- Half the difference of the two entries off the diagonal, in the cyclic order. -/
noncomputable def twist (q : Fin 3 → Fin 3 → ℝ) (a : Fin 3) : ℝ := (q a (a + 1) - q a (a + 2)) / 2

theorem ne₁ (a : Fin 3) : a ≠ a + 1 := by revert a; decide
theorem ne₂ (a : Fin 3) : a + 1 ≠ a + 2 := by revert a; decide
theorem ne₃ (a : Fin 3) : a ≠ a + 2 := by revert a; decide

theorem height_mid (q : Fin 3 → Fin 3 → ℝ) (a : Fin 3) : TwoBumps.height q a = q a a + 2 * mid q a - 1 := by
  rw [TwoBumps.height_eq q a (ne₁ a) (ne₂ a) (ne₃ a), mid]; ring

section Compare

variable {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hp : ∀ a b, ⟪p a, p b⟫ = if a = b then ℓ ^ 2 else 0) (F : TwoBumps.Faces q)
  (hN : ¬ IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m))
include hℓ hp F hN

/-- Two rows cannot be compared at the view `(1 - 2 r, r, r)`. -/
theorem compare_view {r : ℝ} (r0 : 0 < r) (h1 : ∀ a, q a a < TwoBumps.height q a * (1 - 2 * r)) (h2 : ∀ a, TwoBumps.height q a * r < q a a) (a b : Fin 3) :
    ¬ ((q a (a + 1) - TwoBumps.height q a * r) * (TwoBumps.height q b * (1 - 2 * r) - q b b) < (q b (b + 1) - TwoBumps.height q b * r) * (TwoBumps.height q a * (1 - 2 * r) - q a a) ∧
      (q a (a + 2) - TwoBumps.height q a * r) * (TwoBumps.height q b * (1 - 2 * r) - q b b) < (q b (b + 2) - TwoBumps.height q b * r) * (TwoBumps.height q a * (1 - 2 * r) - q a a)) := by
  rintro ⟨hU, hW⟩
  apply hN
  let π : Equiv.Perm (Fin 3) := Equiv.addRight (b - a)
  have π0 : π a = b := by simp [π]
  have π1 : π (a + 1) = b + 1 := by simp only [π, Equiv.coe_addRight]; abel
  have π2 : π (a + 2) = b + 2 := by simp only [π, Equiv.coe_addRight]; abel
  let v : Fin 3 → ℝ := fun l => if l = a then 1 - 2 * r else r
  have v0 : v a = 1 - 2 * r := by simp [v]
  have v1 : v (a + 1) = r := by simp [v]
  have v2 : v (a + 2) = r := by simp [v]
  have w0 : (v ∘ π.symm) b = 1 - 2 * r := by rw [← π0, Function.comp_apply, Equiv.symm_apply_apply, v0]
  have w1 : (v ∘ π.symm) (b + 1) = r := by rw [← π1, Function.comp_apply, Equiv.symm_apply_apply, v1]
  have w2 : (v ∘ π.symm) (b + 2) = r := by rw [← π2, Function.comp_apply, Equiv.symm_apply_apply, v2]
  have := TwoBumps.isRupert_of_bumps (p := p) (L := fun _ => ℓ) (v := v) (π := π) (ne₁ a) (ne₂ a) (ne₃ a) (fun _ => hℓ) hp F (fun _ => rfl)
    ⟨by rw [v0, v1, v2]; ring, v1 ▸ r0, v2 ▸ r0, v0 ▸ h1 a, v1 ▸ h2 _, v2 ▸ h2 _⟩
    (by rw [π0, π1, π2]; exact ⟨by rw [w0, w1, w2]; ring, w1 ▸ r0, w2 ▸ r0, w0 ▸ h1 b, w1 ▸ h2 _, w2 ▸ h2 _⟩)
    (by simp only [π0, π1, TwoBumps.bary, w0, w1, v0, v1, neg_sub]; exact hU)
    (by simp only [π0, π2, TwoBumps.bary, w0, w2, v0, v2, neg_sub]; exact hW) (t := 0) (fun _ => le_rfl) (by simp)
  simpa using this

/-- The same for the view along the axis. -/
theorem compare_axis (h1 : ∀ a, q a a < TwoBumps.height q a) (a b : Fin 3) :
    ¬ (q a (a + 1) * (TwoBumps.height q b - q b b) < q b (b + 1) * (TwoBumps.height q a - q a a) ∧
      q a (a + 2) * (TwoBumps.height q b - q b b) < q b (b + 2) * (TwoBumps.height q a - q a a)) := by
  rintro ⟨hU, hW⟩
  have low : ∀ a, ∀ᶠ r : ℝ in 𝓝[>] 0, TwoBumps.height q a * r < q a a := fun a =>
    CyclicArrows.continuous_lt_nearby (by fun_prop) continuous_const _ (by simpa using F.pos a a)
  have high : ∀ a, ∀ᶠ r : ℝ in 𝓝[>] 0, q a a < TwoBumps.height q a * (1 - 2 * r) := fun a =>
    CyclicArrows.continuous_lt_nearby continuous_const (by fun_prop) _ (by simpa using h1 a)
  have ineq : ∀ j j' : Fin 3, q a j * (TwoBumps.height q b - q b b) < q b j' * (TwoBumps.height q a - q a a) → ∀ᶠ r : ℝ in 𝓝[>] 0,
      (q a j - TwoBumps.height q a * r) * (TwoBumps.height q b * (1 - 2 * r) - q b b) < (q b j' - TwoBumps.height q b * r) * (TwoBumps.height q a * (1 - 2 * r) - q a a) := fun j j' h =>
    CyclicArrows.continuous_lt_nearby (by fun_prop) (by fun_prop) _ (by simpa using h)
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, r0, a1, a2, a3, a4⟩ := (pos.and ((eventually_all.2 high).and ((eventually_all.2 low).and ((ineq _ _ hU).and (ineq _ _ hW))))).exists
  exact compare_view hℓ hp F hN r0 a1 a2 a b ⟨a3, a4⟩

end Compare

/-- If the two ends of an interval do not move in the same direction, then its middle moves less than its half length changes. -/
theorem abs_le_of_not_both {H K x y : ℝ} (h1 : ¬ ((1 + 2 * x + H) * K < (1 + 2 * y + K) * H ∧ (1 - 2 * x + H) * K < (1 - 2 * y + K) * H))
    (h2 : ¬ ((1 + 2 * y + K) * H < (1 + 2 * x + H) * K ∧ (1 - 2 * y + K) * H < (1 - 2 * x + H) * K)) : |H - K| ≤ 2 * |y * H - x * K| := by
  by_contra h
  rw [not_le] at h
  have l := neg_abs_le (y * H - x * K)
  have u := le_abs_self (y * H - x * K)
  rcases le_total K H with s | s
  · rw [abs_of_nonneg (sub_nonneg.2 s)] at h
    exact h1 ⟨by linarith, by linarith⟩
  · rw [abs_of_nonpos (sub_nonpos.2 s)] at h
    exact h2 ⟨by linarith, by linarith⟩

/-- **What failure of the comparisons gives.** -/
theorem compare {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hp : ∀ a b, ⟪p a, p b⟫ = if a = b then ℓ ^ 2 else 0) (B : Box q)
    (hN : ¬ IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)) (a b : Fin 3) :
    |mid q a - mid q b| ≤ 604 / 1000 * |twist q a - twist q b| ∧ |q a a - q b b - 146 / 127 * (mid q a - mid q b)| ≤ 132 / 1000 * |twist q a - twist q b| := by
  have F := faces_of_box B
  have e1 : ∀ a, q a (a + 1) = mid q a + twist q a := fun a => by rw [mid, twist]; ring
  have e2 : ∀ a, q a (a + 2) = mid q a - twist q a := fun a => by rw [mid, twist]; ring
  have b1 : ∀ a, |mid q a + twist q a - 11 / 14| ≤ 1 / 100 := fun a => e1 a ▸ B.off _ _ (ne₁ a)
  have b2 : ∀ a, |mid q a - twist q a - 11 / 14| ≤ 1 / 100 := fun a => e2 a ▸ B.off _ _ (ne₃ a)
  have b3 := B.diag
  have v1 : ∀ a, q a a < TwoBumps.height q a * (1 - 2 * (127 / 400)) := fun a => by
    have h1 := abs_le.1 (b1 a); have h2 := abs_le.1 (b2 a); have h3 := abs_le.1 (b3 a)
    rw [height_mid]; linarith
  have v2 : ∀ a, TwoBumps.height q a * (127 / 400) < q a a := fun a => by
    have h1 := abs_le.1 (b1 a); have h2 := abs_le.1 (b2 a); have h3 := abs_le.1 (b3 a)
    rw [height_mid]; linarith
  have v3 : ∀ a, q a a < TwoBumps.height q a := fun a => by
    have h1 := abs_le.1 (b1 a); have h2 := abs_le.1 (b2 a)
    rw [height_mid]; linarith
  have c0 := compare_axis hℓ hp F hN v3
  have c1 := compare_view hℓ hp F hN (by norm_num) v1 v2
  simp only [e1, e2, height_mid] at c0 c1
  refine twist_bounds (b1 a) (b2 a) (b3 a) ?_ ?_
  · refine abs_le_of_not_both (fun h => c0 a b ⟨?_, ?_⟩) (fun h => c0 b a ⟨?_, ?_⟩) <;> linarith [h.1, h.2]
  · refine abs_le_of_not_both (fun h => c1 a b ⟨?_, ?_⟩) (fun h => c1 b a ⟨?_, ?_⟩) <;> linarith [h.1, h.2]

/-! ## The passage for the extreme rows -/

/-- `numbers`, for the solid. The rows `j` and `π j` have the extreme twists. -/
theorem isRupert_of_extreme {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hp : ∀ a b, ⟪p a, p b⟫ = if a = b then ℓ ^ 2 else 0) (B : Box q)
    (π : Equiv.Perm (Fin 3)) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {E d η f M ε : ℝ}
    (E0 : 0 < E) (d0 : 0 ≤ d) (e₁ : q j i - q (π j) (π i) = d - E) (e₃ : q j k - q (π j) (π k) = d + E) (e₂ : q j j - q (π j) (π j) = 146 / 127 * d + η) (hη : |η| ≤ 132 / 1000 * E)
    (f0 : 0 ≤ f) (fE : f ≤ E) (g₂ : q (π i) (π j) - q i j = M + f) (g₃ : q (π i) (π k) - q i k = M - f) (g₁ : q (π i) (π i) - q i i = 146 / 127 * M + ε)
    (hM : |M| ≤ 604 / 1000 * f) (hε : |ε| ≤ 132 / 1000 * f) : IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m) := by
  have o := fun {a b : Fin 3} (h : a ≠ b) => B.off _ _ (π.injective.ne h)
  obtain ⟨ρ, s₁, s₂, h0, h1, h2, h3, h4, h5, h6⟩ := numbers (B.off _ _ hij.symm) (B.diag j) (B.off _ _ hjk) (B.diag i) (B.off _ _ hij) (B.off _ _ hik)
    (o hij.symm) (B.diag (π j)) (o hjk) (B.diag (π i)) (o hij) (o hik) (o hik.symm) (o hjk.symm) (B.diag (π k)) E0 d0 e₁ e₃ e₂ hη f0 fE g₂ g₃ g₁ hM hε
  have all : ∀ l, l = π i ∨ l = π j ∨ l = π k := fun l => by
    rcases DistortedTriangle.eq_or_of_distinct hij hjk hik (π.symm l) with h | h | h <;> rw [← h] <;> simp
  have ne := fun {a b : Fin 3} (h : a ≠ b) => π.injective.ne h
  have ℓ2 : 0 < ℓ ^ 2 := by positivity
  let pic (σ : ℝ) (e : Fin 3 → Fin 3) (x : Fin 3 → ℝ) : Fin 2 → ℝ :=
    ![ℓ * x (e 0) + 133 / 100 * (ℓ * x (e 2)) + σ * 0 * (133 / 100 * (ℓ * x (e 0)) + 253 / 100 * (ℓ * x (e 1)) - ℓ * x (e 2)),
      ℓ * x (e 1) + 253 / 100 * (ℓ * x (e 2)) + σ * -ρ * (133 / 100 * (ℓ * x (e 0)) + 253 / 100 * (ℓ * x (e 1)) - ℓ * x (e 2))]
  let out (x : Fin 3 → ℝ) := pic (-1) ![i, j, k] x
  let inn (x : Fin 3 → ℝ) := pic 1 (π ∘ ![i, j, k]) x + ![ℓ * s₁, ℓ * s₂]
  let c : Fin 6 → Fin 3 → ℝ := ![0, Pi.single i 1, q j, q i, Pi.single j 1, 0]
  let side (U V X : Fin 2 → ℝ) := (V 0 - U 0) * (X 1 - U 1) - (V 1 - U 1) * (X 0 - U 0)
  -- the five signs are those of `Strict`, multiplied by `ℓ ^ 2`
  have five : ∀ x : Fin 3 → ℝ, Strict (0 + 253 / 100 * 0 + 1 * ρ * (133 / 100 * 1 + 253 / 100 * 0 - 0)) (q j i + 133 / 100 * q j k)
      (q j j + 253 / 100 * q j k + 1 * ρ * (133 / 100 * q j i + 253 / 100 * q j j - q j k)) (q i i + 133 / 100 * q i k)
      (q i j + 253 / 100 * q i k + 1 * ρ * (133 / 100 * q i i + 253 / 100 * q i j - q i k)) (1 + 253 / 100 * 0 + 1 * ρ * (133 / 100 * 0 + 253 / 100 * 1 - 0))
      (x (π i) + 133 / 100 * x (π k) + s₁) (x (π j) + 253 / 100 * x (π k) + -1 * ρ * (133 / 100 * x (π i) + 253 / 100 * x (π j) - x (π k)) + s₂) →
      ∀ m : Fin 5, 0 < side (out (c m.castSucc)) (out (c m.succ)) (inn x) := by
    rintro x ⟨a1, a2, a3, a4, a5⟩ m
    fin_cases m
    · refine (mul_pos ℓ2 a1).trans_eq ?_
      simp [side, out, inn, c, pic, hij.symm, hik.symm]; ring
    · refine (mul_pos ℓ2 a2).trans_eq ?_
      simp [side, out, inn, c, pic, hij.symm, hik.symm]; ring
    · refine (mul_pos ℓ2 a3).trans_eq ?_
      simp [side, out, inn, c, pic]; ring
    · refine (mul_pos ℓ2 a4).trans_eq ?_
      simp [side, out, inn, c, pic, hij, hjk.symm]; ring
    · refine (mul_pos ℓ2 a5).trans_eq ?_
      simp [side, out, inn, c, pic, hij, hjk.symm]; ring
  have s0 : ∀ m, 0 < side (out (c (Fin.castSucc m))) (out (c m.succ)) (inn 0) := five 0 h0
  have s1 : ∀ l m, 0 < side (out (c (Fin.castSucc m))) (out (c m.succ)) (inn (Pi.single l 1)) := by
    intro l
    rcases all l with rfl | rfl | rfl <;> refine five _ ?_
    · simpa only [Pi.single_eq_same, Pi.single_eq_of_ne (ne hij.symm), Pi.single_eq_of_ne (ne hik.symm)] using h1
    · simpa only [Pi.single_eq_same, Pi.single_eq_of_ne (ne hij), Pi.single_eq_of_ne (ne hjk.symm)] using h2
    · simpa only [Pi.single_eq_same, Pi.single_eq_of_ne (ne hik), Pi.single_eq_of_ne (ne hjk)] using h3
  have s2 : ∀ l m, 0 < side (out (c (Fin.castSucc m))) (out (c m.succ)) (inn (q l)) := by
    intro l
    rcases all l with rfl | rfl | rfl
    exacts [five _ h5, five _ h4, five _ h6]
  have := rightAngledSolidIsRupertByOppositeTiltsWithAShift p q (fun _ => ℓ) π i j k hij hjk hik (fun _ => hℓ.ne') hp 0 (133 / 100) (253 / 100) 0 (-ρ) ![ℓ * s₁, ℓ * s₂]
    fun m => ⟨s0 m, fun l => ⟨s1 l m, s2 l m⟩⟩
  simpa using this

/-- Two different indices with the largest and the smallest value. -/
theorem exists_extreme (f : Fin 3 → ℝ) (h : ¬ ∀ a b, f a = f b) : ∃ a b, f b < f a ∧ ∀ c, f b ≤ f c ∧ f c ≤ f a := by
  obtain ⟨a, ha⟩ := Finite.exists_max f
  obtain ⟨b, hb⟩ := Finite.exists_min f
  refine ⟨a, b, lt_of_le_of_ne (hb a) fun e => h fun x y => ?_, fun c => ⟨hb c, ha c⟩⟩
  rw [le_antisymm (ha x) (e ▸ hb x), le_antisymm (ha y) (e ▸ hb y)]

theorem isRupert_of_twists {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ) (hp : ∀ a b, ⟪p a, p b⟫ = if a = b then ℓ ^ 2 else 0) (B : Box q)
    (hne : ¬ ∀ a b, twist q a = twist q b) : IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m) := by
  by_contra hN
  have C := compare hℓ hp B hN
  have e1 : ∀ a, q a (a + 1) = mid q a + twist q a := fun a => by rw [mid, twist]; ring
  have e2 : ∀ a, q a (a + 2) = mid q a - twist q a := fun a => by rw [mid, twist]; ring
  obtain ⟨M, N, hlt, hall⟩ := exists_extreme _ hne
  have hMN : M ≠ N := fun h => hlt.ne' (by rw [h])
  -- the orientation `(j + 2, j, j + 1)`: the row `j` has the largest twist
  have plus : ∀ j h : Fin 3, twist q h < twist q j → (∀ c, twist q h ≤ twist q c ∧ twist q c ≤ twist q j) → mid q h ≤ mid q j → False := by
    intro j h lt al le
    let π : Equiv.Perm (Fin 3) := Equiv.addRight (h - j)
    have π0 : π j = h := by simp [π]
    have π1 : π (j + 1) = h + 1 := by simp only [π, Equiv.coe_addRight]; abel
    have π2 : π (j + 2) = h + 2 := by simp only [π, Equiv.coe_addRight]; abel
    have t1 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
    have t2 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
    have x1 : ∀ j, q (j + 2) j = mid q (j + 2) + twist q (j + 2) := fun j => by have := e1 (j + 2); rwa [t1] at this
    have x2 : ∀ j, q (j + 2) (j + 1) = mid q (j + 2) - twist q (j + 2) := fun j => by have := e2 (j + 2); rwa [t2] at this
    have ff : twist q (j + 2) ≤ twist q (h + 2) := by
      have cases : ∀ j h : Fin 3, h = j ∨ h + 2 = j ∨ j + 2 = h := by decide
      rcases cases j h with r | r | r
      · rw [r]
      · rw [r]; exact (al _).2
      · rw [r]; exact (al _).1
    have c1 := C j h
    have c2 := C (h + 2) (j + 2)
    rw [abs_of_pos (sub_pos.2 lt)] at c1
    rw [abs_of_nonneg (sub_nonneg.2 ff)] at c2
    refine hN (isRupert_of_extreme hℓ hp B π (i := j + 2) (j := j) (k := j + 1) (ne₃ j).symm (ne₁ j) (ne₂ j).symm (E := twist q j - twist q h) (d := mid q j - mid q h)
      (η := q j j - q h h - 146 / 127 * (mid q j - mid q h)) (f := twist q (h + 2) - twist q (j + 2)) (M := mid q (h + 2) - mid q (j + 2))
      (ε := q (h + 2) (h + 2) - q (j + 2) (j + 2) - 146 / 127 * (mid q (h + 2) - mid q (j + 2)))
      (sub_pos.2 lt) (sub_nonneg.2 le) ?_ ?_ ?_ c1.2 (sub_nonneg.2 ff) ?_ ?_ ?_ ?_ c2.1 c2.2)
    · rw [π0, π2, e2, e2]; ring
    · rw [π0, π1, e1, e1]; ring
    · rw [π0]; ring
    · linarith [(al (h + 2)).2, (al (j + 2)).1]
    · rw [π0, π2, x1, x1]; ring
    · rw [π1, π2, x2, x2]; ring
    · rw [π2]; ring
  -- the orientation `(j + 1, j, j + 2)`: the row `j` has the smallest twist
  have minus : ∀ j h : Fin 3, twist q j < twist q h → (∀ c, twist q j ≤ twist q c ∧ twist q c ≤ twist q h) → mid q h ≤ mid q j → False := by
    intro j h lt al le
    let π : Equiv.Perm (Fin 3) := Equiv.addRight (h - j)
    have π0 : π j = h := by simp [π]
    have π1 : π (j + 1) = h + 1 := by simp only [π, Equiv.coe_addRight]; abel
    have π2 : π (j + 2) = h + 2 := by simp only [π, Equiv.coe_addRight]; abel
    have t1 : ∀ j : Fin 3, j + 1 + 2 = j := by decide
    have t2 : ∀ j : Fin 3, j + 1 + 1 = j + 2 := by decide
    have x1 : ∀ j, q (j + 1) j = mid q (j + 1) - twist q (j + 1) := fun j => by have := e2 (j + 1); rwa [t1] at this
    have x2 : ∀ j, q (j + 1) (j + 2) = mid q (j + 1) + twist q (j + 1) := fun j => by have := e1 (j + 1); rwa [t2] at this
    have ff : twist q (h + 1) ≤ twist q (j + 1) := by
      have cases : ∀ j h : Fin 3, h = j ∨ h + 1 = j ∨ j + 1 = h := by decide
      rcases cases j h with r | r | r
      · rw [r]
      · rw [r]; exact (al _).1
      · rw [r]; exact (al _).2
    have c1 := C j h
    have c2 := C (h + 1) (j + 1)
    rw [abs_sub_comm (twist q j), abs_of_pos (sub_pos.2 lt)] at c1
    rw [abs_sub_comm (twist q (h + 1)), abs_of_nonneg (sub_nonneg.2 ff)] at c2
    refine hN (isRupert_of_extreme hℓ hp B π (i := j + 1) (j := j) (k := j + 2) (ne₁ j).symm (ne₃ j) (ne₂ j) (E := twist q h - twist q j) (d := mid q j - mid q h)
      (η := q j j - q h h - 146 / 127 * (mid q j - mid q h)) (f := twist q (j + 1) - twist q (h + 1)) (M := mid q (h + 1) - mid q (j + 1))
      (ε := q (h + 1) (h + 1) - q (j + 1) (j + 1) - 146 / 127 * (mid q (h + 1) - mid q (j + 1)))
      (sub_pos.2 lt) (sub_nonneg.2 le) ?_ ?_ ?_ c1.2 (sub_nonneg.2 ff) ?_ ?_ ?_ ?_ c2.1 c2.2)
    · rw [π0, π1, e1, e1]; ring
    · rw [π0, π2, e2, e2]; ring
    · rw [π0]; ring
    · linarith [(al (h + 1)).1, (al (j + 1)).2]
    · rw [π0, π1, x1, x1]; ring
    · rw [π1, π2, x2, x2]; ring
    · rw [π1]; ring
  rcases le_total (mid q N) (mid q M) with h | h
  · exact plus M N hlt hall h
  · exact minus N M hlt hall h

theorem _root_.MinimalityExtra.equalLengthSolidNearTheSeptopertIsRupertOrSymmetric : EqualLengthSolidNearTheSeptopertIsRupertOrSymmetric := by
  intro p q ℓ hℓ hp hd ho
  have B : Box q := ⟨hd, ho⟩
  by_cases hN : IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m)
  · exact .inl hN
  right
  have tw : ∀ a b, twist q a = twist q b := by
    by_contra h; exact hN (isRupert_of_twists hℓ hp B h)
  have C := compare hℓ hp B hN
  have hm : ∀ a b, mid q a = mid q b := fun a b => by
    have := (C a b).1
    rw [tw a b, sub_self, abs_zero, mul_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have hz : ∀ a b, q a a = q b b := fun a b => by
    have := (C a b).2
    rw [tw a b, hm a b, sub_self, sub_self, abs_zero, mul_zero, mul_zero, sub_zero] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  have e1 : ∀ a b, q a (a + 1) = q b (b + 1) := fun a b => by
    have h1 := tw a b; have h2 := hm a b
    simp only [twist, mid] at h1 h2; linarith
  have e2 : ∀ a b, q a (a + 2) = q b (b + 2) := fun a b => by
    have h1 := tw a b; have h2 := hm a b
    simp only [twist, mid] at h1 h2; linarith
  have xy : q 0 1 = q 0 2 := by
    by_contra h
    have z0 := abs_le.1 (hd 0); have x0 := abs_le.1 (ho 0 1 (by decide)); have y0 := abs_le.1 (ho 0 2 (by decide))
    have R := (rightAngledSolidWithEqualLengthsAndChiralCoordinatesIsLocallyRupert p (q 0 0) (q 0 1) (q 0 2) 0 (CyclicArrows.independent_of_lengths (L := fun _ => ℓ) (fun _ => hℓ) hp)
      (fun l m h => by rw [hp, ite_eq_right h]) (fun l m => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hp, hp]; simp)
      (by linarith) (by linarith) (by linarith) (by linarith) h (fun _ => le_rfl) (by simp)).isRupert
    have eq : (![![q 0 0, q 0 1, q 0 2], ![q 0 2, q 0 0, q 0 1], ![q 0 1, q 0 2, q 0 0]] : Fin 3 → Fin 3 → ℝ) = q := by
      ext a b
      fin_cases a <;> fin_cases b
      exacts [rfl, rfl, rfl, e2 0 1, hz 0 1, e1 0 1, e1 0 2, e2 0 2, hz 0 2]
    rw [eq] at R
    exact hN (by simpa using R)
  have all : ∀ a b, a ≠ b → q a b = q 0 1 := by
    intro a b h
    have : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ b = a + 2 := by decide
    rcases this a b h with rfl | rfl
    · exact e1 a 0
    · exact (e2 a 0).trans xy.symm
  exact ⟨hz, fun a b c d h h' => (all a b h).trans (all c d h').symm⟩

/-- An example that is not symmetric: the Septopert with one coordinate changed from `11 / 14` to `79 / 100`. -/
theorem example_isRupert : IsRupert ({0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, EuclideanSpace.single 2 1} ∪
    Finset.univ.image fun l => ∑ m, (![![2 / 7, 79 / 100, 11 / 14], ![11 / 14, 2 / 7, 11 / 14], ![11 / 14, 11 / 14, 2 / 7]] : Fin 3 → Fin 3 → ℝ) l m • (EuclideanSpace.single m 1 : ℝ³)) := by
  refine (equalLengthSolidNearTheSeptopertIsRupertOrSymmetric (fun l => EuclideanSpace.single l 1) _ 1 one_pos (OppositeTilts.axes fun _ => 1) ?_ ?_).resolve_right fun h => ?_
  · intro a; fin_cases a <;> norm_num
  · intro a b h
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | norm_num [abs_le]
  · have := h.2 0 1 0 2 (by decide) (by decide)
    norm_num at this

end EqualLengthBox
