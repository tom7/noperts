module

public import MinimalityExtra
public import MinimalityExtra.LevelLine

/-!
# A block of deep corners that turns the outline by 180 degrees

Proof of `TurningBlockIsLocallyRupert`. Lower a level from the deepest corner of the block. The corners below the level are consecutive.
At the beginning the two edges that the level meets go apart, and when the whole block is below the level, they do not (`turn_le`). When this
changes, the level is at a corner, and this corner is a farthest one from the edge on the other side. So `LevelLineOfRimIsLocallyRupert` applies.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

namespace TurningBlock

local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring))

variable {V : Finset ℝ³} {u m : ℝ³} {k b : ℕ} {y : ℕ → ℝ³}

/-- The corners of a convex outline are in order, seen from the first one. -/
theorem fan (hk : 3 ≤ k) (hV : ∀ i < k, y i ∈ V) (hinj : ∀ i < k, ∀ j < k, y i = y j → i = j)
    (hsup : ∀ i < k, ∀ v ∈ V, v ≠ y i → v ≠ y (i + 1) → 0 < det3 (y (i + 1) - y i) (v - y i) u) :
    ∀ n, n < k → ∀ i, 1 ≤ i → i < n → 0 < det3 (y i - y 0) (y n - y 0) u := by
  intro n
  induction n with
  | zero => intro _ i h1 h2; omega
  | succ n ih =>
    intro hn i h1 h2
    have step : 0 < det3 (y n - y 0) (y (n + 1) - y 0) u := by
      have := hsup n (by omega) (y 0) (hV 0 (by omega)) (fun h => by have := hinj _ (by omega) _ (by omega) h; omega)
        (fun h => by have := hinj _ (by omega) _ hn h; omega)
      refine lt_of_lt_of_eq this ?_
      coords
    rcases (show i ≤ n by omega).eq_or_lt with rfl | h3
    · exact step
    · have a1 := ih (by omega) i h1 h3
      have first : ∀ j, 2 ≤ j → j < k → 0 < det3 (y 1 - y 0) (y j - y 0) u := fun j h2 hj =>
        hsup 0 (by omega) (y j) (hV j hj) (fun h => by have := hinj _ hj _ (by omega) h; omega)
          (fun h => by have := hinj _ hj _ (by omega) h; omega)
      have b1 := first n (by omega) (by omega)
      have b2 := first (n + 1) (by omega) hn
      have b3 : 0 ≤ det3 (y 1 - y 0) (y i - y 0) u := by
        rcases h1.eq_or_lt with rfl | h
        · refine le_of_eq ?_; coords
        · exact (first i h (by omega)).le
      have e : det3 (y 1 - y 0) (y n - y 0) u * det3 (y i - y 0) (y (n + 1) - y 0) u =
          det3 (y 1 - y 0) (y i - y 0) u * det3 (y n - y 0) (y (n + 1) - y 0) u +
          det3 (y 1 - y 0) (y (n + 1) - y 0) u * det3 (y i - y 0) (y n - y 0) u := by coords
      have := mul_nonneg b3 step.le
      have := mul_pos b2 a1
      exact pos_of_mul_pos_right (by rw [e]; linarith) b1.le

/-- The algebra of `turn_le`, for one corner of the block. -/
theorem slope_sign {A C p p' w1 w2 : ℝ} (hp : 0 ≤ p) (hw1 : 0 < w1) (hw2 : 0 < w2) (hp' : p' ≤ w2) (hc : 0 < p' * w1 - p * w2)
    (h1 : 0 ≤ p' * A + p * C) (h2 : (w2 - p') * A + (w1 - p) * C ≤ 0) : 0 ≤ A ∧ p < w1 := by
  have h3 : p < w1 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right hp' hw1.le, mul_le_mul_of_nonneg_right h hw2.le]
  refine ⟨?_, h3⟩
  have e : (p' * w1 - p * w2) * A = (w1 - p) * (p' * A + p * C) - p * ((w2 - p') * A + (w1 - p) * C) := by ring
  have h4 : 0 ≤ (p' * w1 - p * w2) * A := by
    rw [e]
    have := mul_nonneg (sub_nonneg.2 h3.le) h1
    have := mul_nonneg hp (neg_nonneg.2 h2)
    linarith
  exact nonneg_of_mul_nonneg_right h4 hc

/-- Two opposite parallel lines touch the block: So the outline turns by at least 180 degrees in it. -/
theorem turn_le {c d : ℕ} (hk : 3 ≤ k) (hbk : b < k) (hyk : y k = y 0) (hV : ∀ i < k, y i ∈ V)
    (hinj : ∀ i < k, ∀ j < k, y i = y j → i = j)
    (hsup : ∀ i < k, ∀ v ∈ V, v ≠ y i → v ≠ y (i + 1) → 0 < det3 (y (i + 1) - y i) (v - y i) u)
    (hm : m ≠ 0) (hmu : ⟪m, u⟫ = 0) (hc : 1 ≤ c) (hcb : c ≤ b) (hd : 1 ≤ d) (hdb : d ≤ b)
    (hcd : ∀ i < k, ⟪m, y d⟫ ≤ ⟪m, y i⟫ ∧ ⟪m, y i⟫ ≤ ⟪m, y c⟫) :
    det3 (y 1 - y 0) (y (b + 1) - y b) u ≤ 0 := by
  by_contra! hD
  have hne : ∀ i < k, ∀ j < k, i ≠ j → y i ≠ y j := fun i hi j hj h h' => h (hinj i hi j hj h')
  rcases (show b + 1 ≤ k by omega).eq_or_lt with h | h
  · have h1 := hsup b hbk (y 1) (hV 1 (by omega)) (hne _ (by omega) _ hbk (by omega))
      (by rw [h, hyk]; exact hne _ (by omega) _ (by omega) (by omega))
    rw [h, hyk] at h1 hD
    have e : det3 (y 0 - y b) (y 1 - y b) u = -det3 (y 1 - y 0) (y 0 - y b) u := by coords
    linarith
  · set w1 := det3 (y 1 - y 0) (y (b + 1) - y 0) u with hw1
    set w2 := det3 (y (b + 1) - y 0) (y (b + 1) - y b) u with hw2
    have w1p : 0 < w1 := fan hk hV hinj hsup (b + 1) h 1 le_rfl (by omega)
    have w2p : 0 < w2 := by
      refine lt_of_lt_of_eq (hsup b hbk (y 0) (hV 0 (by omega)) (hne _ (by omega) _ hbk (by omega)) (hne _ (by omega) _ h (by omega))) ?_
      rw [hw2]; coords
    have key : ∀ i, 1 ≤ i → i ≤ b → 0 ≤ det3 (y 1 - y 0) (y i - y 0) u ∧ det3 (y i - y 0) (y (b + 1) - y b) u ≤ w2 ∧
        0 < det3 (y i - y 0) (y (b + 1) - y b) u * w1 - det3 (y 1 - y 0) (y i - y 0) u * w2 := by
      intro i h1 h2
      refine ⟨?_, ?_, ?_⟩
      · rcases h1.eq_or_lt with rfl | h3
        · refine le_of_eq ?_; coords
        · exact (fan hk hV hinj hsup i (by omega) 1 le_rfl h3).le
      · have : 0 ≤ det3 (y (b + 1) - y b) (y i - y b) u := by
          rcases h2.eq_or_lt with rfl | h3
          · refine le_of_eq ?_; coords
          · exact (hsup b hbk (y i) (hV i (by omega)) (hne _ (by omega) _ hbk (by omega)) (hne _ (by omega) _ h (by omega))).le
        have e : w2 - det3 (y i - y 0) (y (b + 1) - y b) u = det3 (y (b + 1) - y b) (y i - y b) u := by rw [hw2]; coords
        linarith
      · refine lt_of_lt_of_eq (mul_pos hD (fan hk hV hinj hsup (b + 1) h i h1 (by omega))) ?_
        rw [hw1, hw2]; coords
    have ev : ∀ v, det3 (y 1 - y 0) (y (b + 1) - y b) u * ⟪m, v⟫ =
        det3 v (y (b + 1) - y b) u * ⟪m, y 1 - y 0⟫ + det3 (y 1 - y 0) v u * ⟪m, y (b + 1) - y b⟫ := fun v => by
      rw [LevelLine.cramer_inner' _ _ v u m, hmu, mul_zero, add_zero]
    set A := ⟪m, y 1 - y 0⟫
    set C := ⟪m, y (b + 1) - y b⟫
    have e1 : ∀ i, det3 (y i - y 0) (y (b + 1) - y b) u * A + det3 (y 1 - y 0) (y i - y 0) u * C =
        det3 (y 1 - y 0) (y (b + 1) - y b) u * (⟪m, y i⟫ - ⟪m, y 0⟫) := fun i => by rw [← inner_sub_right, ev]
    have e2 : ∀ i, (w2 - det3 (y i - y 0) (y (b + 1) - y b) u) * A + (w1 - det3 (y 1 - y 0) (y i - y 0) u) * C =
        det3 (y 1 - y 0) (y (b + 1) - y b) u * (⟪m, y (b + 1)⟫ - ⟪m, y i⟫) := fun i => by
      have h1 := e1 i
      have h2 := e1 (b + 1)
      linear_combination h2 - h1
    obtain ⟨c1, c2, c3⟩ := key c hc hcb
    obtain ⟨d1, d2, d3⟩ := key d hd hdb
    have m1 := mul_nonneg hD.le (sub_nonneg.2 (hcd 0 (by omega)).2)
    have m2 := mul_nonneg hD.le (sub_nonneg.2 (hcd (b + 1) h).2)
    have m3 := mul_nonneg hD.le (sub_nonneg.2 (hcd 0 (by omega)).1)
    have m4 := mul_nonneg hD.le (sub_nonneg.2 (hcd (b + 1) h).1)
    have c4 := slope_sign (A := A) (C := C) c1 w1p w2p c2 c3 (by rw [e1]; exact m1) (by rw [e2]; linarith)
    have d4 := slope_sign (A := -A) (C := -C) d1 w1p w2p d2 d3 (by linarith [e1 d]) (by linarith [e2 d])
    have A0 : A = 0 := le_antisymm (by linarith [d4.1]) c4.1
    have C1 := e2 c
    have C2 := e2 d
    rw [A0, mul_zero, zero_add] at C1 C2
    have C0 : C = 0 := by
      refine le_antisymm ?_ ?_
      · exact nonpos_of_mul_nonpos_right (by rw [C1]; linarith) (sub_pos.2 c4.2)
      · exact nonneg_of_mul_nonneg_right (by rw [C2]; linarith) (sub_pos.2 d4.2)
    have := ev m
    rw [A0, C0, mul_zero, mul_zero, add_zero] at this
    exact hm (inner_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hD.ne'))

theorem _root_.MinimalityExtra.turningBlockIsLocallyRupert : TurningBlockIsLocallyRupert := by
  intro V u m σ k b q c d y hk hbk hper hV hinj hsup hdeep hq hqb hrise hfall hne hm hmu hc hcb hd hdb hcd
  classical
  have hyk : y k = y 0 := by simpa using hper 0
  set P : ℕ → ℝ := fun i => σ * ⟪u, y i⟫ with hP
  have Pper : ∀ n, k ≤ n → P n = P (n - k) := fun n hn => by simp only [hP]; rw [← hper (n - k), Nat.sub_add_cancel hn]
  have P0 : ∀ i, 1 ≤ i → i ≤ b → P 0 < P i := fun i h1 h2 => by
    have := hdeep i h1 h2 k hbk le_rfl
    rwa [hyk] at this
  have up : ∀ n i, 1 ≤ i → i + n + 1 ≤ q → P i < P (i + n + 1) := by
    intro n i h1
    induction n with
    | zero => intro h2; exact hrise i h1 (by omega)
    | succ n ih => intro h2; exact (ih (by omega)).trans (hrise _ (by omega) (by omega))
  have up' : ∀ i j, 1 ≤ i → i < j → j ≤ q → P i < P j := fun i j h1 h2 h3 => by
    have := up (j - i - 1) i h1 (by omega)
    rwa [show i + (j - i - 1) + 1 = j by omega] at this
  have dn : ∀ n i, q ≤ i → i + n + 1 ≤ b → P (i + n + 1) < P i := by
    intro n i h1
    induction n with
    | zero => intro h2; exact hfall i h1 (by omega)
    | succ n ih => intro h2; exact (hfall _ (by omega) (by omega)).trans (ih (by omega))
  have dn' : ∀ i j, q ≤ i → i < j → j ≤ b → P j < P i := fun i j h1 h2 h3 => by
    have := dn (j - i - 1) i h1 (by omega)
    rwa [show i + (j - i - 1) + 1 = j by omega] at this
  have Pne : ∀ i j, 1 ≤ i → i < j → j ≤ b → P i ≠ P j := fun i j h1 h2 h3 h => by
    have hσ : σ ≠ 0 := by
      rintro rfl
      have := hdeep 1 le_rfl (by omega) k hbk le_rfl
      simp at this
    exact hne i j h1 h2 h3 (mul_left_cancel₀ hσ h)
  have rim := fun (T a : ℕ) (σ' : ℝ) (ha : 1 ≤ a) (hak : a + 1 < k) (hT : T < k) => levelLineOfRimIsLocallyRupert V u σ' k a (fun n => y (T + n)) ha hak
    (by simpa using hper T)
    (fun i hi => by
      rcases lt_or_ge (T + i) k with h | h
      · exact hV _ h
      · have := hper (T + i - k); rw [Nat.sub_add_cancel h] at this
        change y (T + i) ∈ V; rw [this]; exact hV _ (by omega))
    (fun i hi j hj h => by
      have red : ∀ n < k, ∃ n' < k, y (T + n) = y n' ∧ (n' = T + n ∨ n' + k = T + n) := fun n hn => by
        rcases lt_or_ge (T + n) k with h | h
        · exact ⟨_, h, rfl, Or.inl rfl⟩
        · refine ⟨T + n - k, by omega, ?_, Or.inr (by omega)⟩
          rw [← hper (T + n - k), Nat.sub_add_cancel h]
      obtain ⟨i', hi', e1, f1⟩ := red i hi
      obtain ⟨j', hj', e2, f2⟩ := red j hj
      have := hinj i' hi' j' hj' (by rw [← e1, ← e2]; exact h)
      omega)
    (fun i hi v hv h1 h2 => by
      rcases lt_or_ge (T + i) k with h | h
      · exact hsup _ h v hv h1 h2
      · have e1 := hper (T + i - k)
        have e2 := hper (T + i - k + 1)
        rw [Nat.sub_add_cancel h] at e1
        rw [show T + i - k + 1 + k = T + (i + 1) by omega] at e2
        rw [e1] at h1 ⊢
        rw [e2] at h2 ⊢
        exact hsup _ (by omega) v hv h1 h2)
  have hin : ∀ i j, σ * ⟪u, y i - y j⟫ = P i - P j := fun i j => by simp only [hP, inner_sub_right]; ring
  -- the levels that meet two edges that go apart
  set S := (Icc 1 q ×ˢ Icc q b).filter fun e => P (e.1 - 1) < P e.2 ∧ P (e.2 + 1) < P e.1 ∧
    0 < det3 (y e.1 - y (e.1 - 1)) (y (e.2 + 1) - y e.2) u with hS
  have hmem : ∀ i j, (i, j) ∈ S ↔ ((1 ≤ i ∧ i ≤ q) ∧ q ≤ j ∧ j ≤ b) ∧ P (i - 1) < P j ∧ P (j + 1) < P i ∧
      0 < det3 (y i - y (i - 1)) (y (j + 1) - y j) u := fun i j => by simp [hS]
  have before : ∀ i, 1 ≤ i → i ≤ q → P (i - 1) < P i := fun i h1 h2 => by
    rcases h1.eq_or_lt with rfl | h
    · exact P0 1 le_rfl (by omega)
    · exact up' _ _ (by omega) (by omega) h2
  have after : ∀ j, q ≤ j → j ≤ b → P (j + 1) < P j := fun j h1 h2 => by
    rcases h2.eq_or_lt with rfl | h
    · exact hdeep j (by omega) le_rfl _ (by omega) (by omega)
    · exact hfall j h1 h
  have hstart : (q, q) ∈ S := by
    rw [hmem]
    refine ⟨⟨⟨hq, le_rfl⟩, le_rfl, hqb⟩, before q hq le_rfl, after q le_rfl hqb, ?_⟩
    obtain ⟨n, hn, e, hn'⟩ : ∃ n < k, y (q + 1) = y n ∧ (n = q + 1 ∨ n = 0 ∧ q + 1 = k) := by
      rcases (show q + 1 ≤ k by omega).eq_or_lt with h | h
      · exact ⟨0, by omega, by rw [h, hyk], Or.inr ⟨rfl, h⟩⟩
      · exact ⟨_, h, rfl, Or.inl rfl⟩
    have := hsup (q - 1) (by omega) (y n) (hV n hn) (fun h => by have := hinj _ hn _ (by omega) h; omega)
      (fun h => by have := hinj _ hn _ (by omega) h; omega)
    rw [Nat.sub_add_cancel hq, ← e] at this
    refine lt_of_lt_of_eq this ?_
    coords
  obtain ⟨⟨i, j⟩, hij, hmax⟩ := S.exists_max_image (fun e => e.2 + (q - e.1)) ⟨_, hstart⟩
  obtain ⟨⟨⟨hi1, hiq⟩, hqj, hjb⟩, h1, h2, h3⟩ := (hmem i j).1 hij
  have hout : ∀ i, 1 ≤ i → i ≤ b → P (b + 1) < P i := fun i h1 h2 => hdeep i h1 h2 _ (by omega) (by omega)
  rcases lt_trichotomy (P (i - 1)) (P (j + 1)) with h | h | h
  · -- the next corner is `y (j + 1)`, or the block is complete
    by_cases hjb' : j = b
    · by_cases hi : i = 1
      · subst hi hjb'
        exact absurd (turn_le hk hbk hyk hV hinj hsup hm hmu hc hcb hd hdb hcd) (not_le.2 h3)
      · subst hjb'
        exact absurd h (not_lt.2 (hout (i - 1) (by omega) (by omega)).le)
    have h4 : det3 (y i - y (i - 1)) (y (j + 1 + 1) - y (j + 1)) u ≤ 0 := by
      by_contra! hc
      have := hmax (i, j + 1) ((hmem _ _).2 ⟨⟨⟨hi1, hiq⟩, by omega, by omega⟩, h, (after _ (by omega) (by omega)).trans h2, hc⟩)
      simp only at this
      omega
    refine rim (j + 1) (i - 1 + k - (j + 1)) σ (by omega) (by omega) (by omega) (fun n hn hn' => ?_) (fun n hn hn' => ?_) ?_ ?_
    · rw [hin, sub_neg, add_zero]
      rcases le_or_gt (j + 1 + n) b with a | a
      · exact dn' _ _ (by omega) (by omega) a
      rcases le_or_gt (j + 1 + n) k with a' | a'
      · exact hdeep _ (by omega) (by omega) _ a a'
      rw [Pper _ a'.le]
      rcases (show j + 1 + n - k ≤ i - 1 by omega).eq_or_lt with a'' | a''
      · rw [a'']; exact h
      · exact (up' _ _ (by omega) a'' (by omega)).trans h
    · rw [hin, sub_pos, add_zero, Pper (j + 1 + n) (by omega)]
      rcases le_or_gt (j + 1 + n - k) q with a | a
      · rcases (show i ≤ j + 1 + n - k by omega).eq_or_lt with a' | a'
        · rw [← a']; exact h2
        · exact h2.trans (up' _ _ hi1 a' a)
      · exact dn' _ _ a.le (by omega) (by omega)
    · have e1 : y (j + 1 + (i - 1 + k - (j + 1) + 1)) = y i := by rw [← hper i]; congr 1; omega
      have e2 : y (j + 1 + (i - 1 + k - (j + 1))) = y (i - 1) := by rw [← hper (i - 1)]; congr 1; omega
      rw [e1, e2, add_zero]; exact h4
    · have e1 : y (j + 1 + (i - 1 + k - (j + 1) + 1)) = y i := by rw [← hper i]; congr 1; omega
      have e2 : y (j + 1 + (i - 1 + k - (j + 1))) = y (i - 1) := by rw [← hper (i - 1)]; congr 1; omega
      have e3 : y (j + 1 + (k - 1)) = y j := by rw [← hper j]; congr 1; omega
      rw [e1, e2, e3, add_zero]
      refine le_of_eq_of_le ?_ (neg_nonpos.2 h3.le)
      coords
  · -- two corners of the block with the same depth
    exfalso
    by_cases hi : i = 1
    · subst hi
      by_cases hjb' : j = b
      · subst hjb'
        exact absurd (turn_le hk hbk hyk hV hinj hsup hm hmu hc hcb hd hdb hcd) (not_le.2 h3)
      · exact (P0 (j + 1) (by omega) (by omega)).ne h
    · by_cases hjb' : j = b
      · subst hjb'
        exact (hout (i - 1) (by omega) (by omega)).ne' h
      · exact Pne (i - 1) (j + 1) (by omega) (by omega) (by omega) h
  · -- the next corner is `y (i - 1)`, or the block is complete
    by_cases hi : i = 1
    · subst hi
      by_cases hjb' : j = b
      · subst hjb'
        exact absurd (turn_le hk hbk hyk hV hinj hsup hm hmu hc hcb hd hdb hcd) (not_le.2 h3)
      · exact absurd h (not_lt.2 (P0 (j + 1) (by omega) (by omega)).le)
    have h4 : det3 (y (i - 1) - y (i - 1 - 1)) (y (j + 1) - y j) u ≤ 0 := by
      by_contra! hc
      have := hmax (i - 1, j) ((hmem _ _).2 ⟨⟨⟨by omega, by omega⟩, hqj, hjb⟩, (before _ (by omega) (by omega)).trans h1, h, hc⟩)
      simp only at this
      omega
    have s : ∀ x : ℝ³, -σ * ⟪u, x⟫ = -(σ * ⟪u, x⟫) := fun x => by ring
    refine rim (i - 1) (j + 1 - i) (-σ) (by omega) (by omega) (by omega) (fun n hn hn' => ?_) (fun n hn hn' => ?_) ?_ ?_
    · rw [s, hin, neg_lt_zero, sub_pos, add_zero]
      rcases le_or_gt (i - 1 + n) q with a | a
      · exact up' _ _ (by omega) (by omega) a
      · rcases (show i - 1 + n ≤ j by omega).eq_or_lt with a' | a'
        · rw [a']; exact h1
        · exact h1.trans (dn' _ _ a.le a' hjb)
    · rw [s, hin, neg_pos, sub_neg, add_zero]
      rcases le_or_gt (i - 1 + n) b with a | a
      · rcases (show j + 1 ≤ i - 1 + n by omega).eq_or_lt with a' | a'
        · rw [← a']; exact h
        · exact (dn' _ _ (by omega) a' a).trans h
      rcases le_or_gt (i - 1 + n) k with a' | a'
      · exact hdeep _ (by omega) (by omega) _ a a'
      rw [Pper _ a'.le]
      exact up' _ _ (by omega) (by omega) (by omega)
    · rw [show i - 1 + (j + 1 - i + 1) = j + 1 by omega, show i - 1 + (j + 1 - i) = j by omega, show i - 1 + 1 = i by omega, add_zero]
      refine le_of_eq_of_le ?_ (neg_nonpos.2 h3.le)
      coords
    · have e3 : y (i - 1 + (k - 1)) = y (i - 1 - 1) := by rw [← hper (i - 1 - 1)]; congr 1; omega
      rw [e3, show i - 1 + (j + 1 - i + 1) = j + 1 by omega, show i - 1 + (j + 1 - i) = j by omega, add_zero]
      refine le_of_eq_of_le ?_ h4
      coords

end TurningBlock

end MinimalityExtra
