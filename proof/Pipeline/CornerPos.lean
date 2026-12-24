module

public import Pipeline.CapChart

@[expose] public section

/-!
# Strict positivity from the Bernstein coefficients and the corners of a box

A polynomial with nonnegative tensor Bernstein coefficients on a box is nonnegative there (`NPoly.lowerDeg_le_eval`).
If it is moreover positive at the corners of the box, it is positive on the whole box: each Bernstein weight of some corner
is positive. The corners where a variable vanishes can be left out if only points with positive values of this variable
matter (`NPoly.cornerPos_sound`). This is what a blow-up needs: there the polynomials may vanish at blow-up radius 0.
-/

namespace Noperts.Pipeline

namespace Bernstein

open Finset

/-- Nonnegative Bernstein coefficients, the last one positive, and the first one positive or `y ≠ 0`. -/
theorem bernstein_pos (d : ℕ) (a : ℕ → ℝ) (h : ∀ k ≤ d, 0 ≤ coeff d a k) (hd : 0 < coeff d a d) {y : ℝ} (h0 : 0 ≤ y)
    (h1 : y ≤ 1) (hy : 0 < y ∨ 0 < coeff d a 0) : 0 < ∑ j ∈ range (d + 1), a j * y ^ j := by
  rw [eval_eq_sum_coeff_basis]
  have hn : ∀ k ∈ range (d + 1), 0 ≤ coeff d a k * basis d k y := fun k hk =>
    mul_nonneg (h k (by rw [mem_range] at hk; omega)) (basis_nonneg d k h0 h1)
  rcases h0.lt_or_eq with hp | hz
  · refine lt_of_lt_of_le (mul_pos hd ?_) (single_le_sum hn (mem_range.mpr (Nat.lt_succ_self d)))
    simp only [basis, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    exact pow_pos hp d
  · subst hz
    have h2 := hy.resolve_left (lt_irrefl _)
    refine lt_of_lt_of_le (mul_pos h2 ?_) (single_le_sum hn (mem_range.mpr (Nat.succ_pos d)))
    simp [basis]

end Bernstein

namespace NPoly

theorem le_length_pad (k n : ℕ) (p : List (NPoly k)) : n ≤ (pad k n p).length := by
  unfold pad
  rw [List.length_append, List.length_replicate]
  omega

/-- `p` is positive at the corners of the box, except at those where a variable in `S` is 0. -/
def cornerPos : (k : ℕ) → (Fin k → ℕ) → (Fin k → Bool) → NPoly k → (Fin k → ℚ × ℚ) → Bool
  | 0, _, _, c, _ => decide (0 < IcoQ.lo c)
  | k + 1, deg, S, p, box =>
    let q := shift k (box 0).1 (box 0).2 (pad k (deg 0 + 1) (p : List (NPoly k)))
    cornerPos k (Fin.tail deg) (Fin.tail S) (bern k q (q.length - 1)) (Fin.tail box) &&
      ((S 0 && decide ((box 0).1 = 0)) || cornerPos k (Fin.tail deg) (Fin.tail S) (bern k q 0) (Fin.tail box))

/-- Nonnegative Bernstein coefficients and positive corners make `p` positive where the variables in `S` are. -/
theorem cornerPos_sound : ∀ (k : ℕ) (deg : Fin k → ℕ) (S : Fin k → Bool) (p : NPoly k) (box : Fin k → ℚ × ℚ)
    (y : Fin k → ℝ), (∀ i, 0 ≤ (box i).2) → InBox box y → 0 ≤ lowerDeg k deg p box →
    cornerPos k deg S p box = true → (∀ i, S i = true → 0 < y i) → 0 < eval k p y
  | 0, _, _, c, _, _, _, _, _, h, _ => by
    have h1 : 0 < IcoQ.lo c := of_decide_eq_true h
    exact lt_of_lt_of_le (by exact_mod_cast h1) (IcoQ.lo_le_val c)
  | k + 1, deg, S, p, box, y, hh, hy, hl, hc, hS => by
    set lo := (box 0).1 with hlo'
    set h := (box 0).2
    have h0 : (0 : ℝ) ≤ h := by exact_mod_cast hh 0
    obtain ⟨hlo, hhi⟩ := hy 0
    obtain ⟨t, ht0, ht1, hx⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ y 0 = lo + h * t := by
      rcases h0.lt_or_eq with hp | hz
      · refine ⟨(y 0 - lo) / h, div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith), ?_⟩
        field_simp
        ring
      · exact ⟨0, le_refl _, zero_le_one, by rw [← hz] at hhi; linarith⟩
    have hyt : InBox (Fin.tail box) (Fin.tail y) := fun i => hy i.succ
    have hht : ∀ i, 0 ≤ (Fin.tail box i).2 := fun i => hh i.succ
    have hSt : ∀ i, Fin.tail S i = true → 0 < Fin.tail y i := fun i => hS i.succ
    set q := shift k lo h (pad k (deg 0 + 1) (p : List (NPoly k))) with hqdef
    have hl' : 0 ≤ minList ((List.range q.length).map fun i => lowerDeg k (Fin.tail deg) (bern k q i) (Fin.tail box)) := hl
    have hc' : (cornerPos k (Fin.tail deg) (Fin.tail S) (bern k q (q.length - 1)) (Fin.tail box) &&
      ((S 0 && decide ((box 0).1 = 0)) ||
        cornerPos k (Fin.tail deg) (Fin.tail S) (bern k q 0) (Fin.tail box))) = true := hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc'
    obtain ⟨hlast, hfirst⟩ := hc'
    show 0 < horner (fun q => eval k q (Fin.tail y)) (y 0) (p : List (NPoly k))
    rw [← horner_pad k (deg 0 + 1) (p : List (NPoly k)), hx, horner_shift, horner_eq_sum]
    obtain ⟨d, hd⟩ : ∃ d, q.length = d + 1 := by
      refine ⟨q.length - 1, ?_⟩
      have : 0 < q.length := by
        rw [hqdef, length_shift]
        exact lt_of_lt_of_le (Nat.succ_pos _) (le_length_pad k (deg 0 + 1) p)
      omega
    have hge : ∀ i ≤ d, 0 ≤ lowerDeg k (Fin.tail deg) (bern k q i) (Fin.tail box) := fun i hi =>
      hl'.trans (minList_le _ _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))
    have hco : ∀ i, eval k (bern k q i) (Fin.tail y) =
        Bernstein.coeff d (cf (fun q => eval k q (Fin.tail y)) q) i := by
      intro i
      rw [eval_bern, hd, Nat.add_sub_cancel]
    rw [hd, Nat.add_sub_cancel] at hlast
    rw [← hqdef, hd]
    refine Bernstein.bernstein_pos d _ (fun i hi => ?_) ?_ ht0 ht1 ?_
    · rw [← hco]
      exact le_trans (by exact_mod_cast hge i hi) (lowerDeg_le_eval k (Fin.tail deg) _ _ _ hht hyt)
    · rw [← hco]
      exact cornerPos_sound k _ _ _ _ _ hht hyt (hge d le_rfl) hlast hSt
    · rcases hfirst with ⟨hS0, hz⟩ | hfirst
      · left
        have hy0 := hS 0 hS0
        have hz' : (lo : ℝ) = 0 := by rw [hlo', hz]; norm_num
        rw [hx, hz', zero_add] at hy0
        exact pos_of_mul_pos_right hy0 h0
      · right
        rw [← hco]
        exact cornerPos_sound k _ _ _ _ _ hht hyt (hge 0 (Nat.zero_le d)) hfirst hSt

end NPoly

end Noperts.Pipeline
