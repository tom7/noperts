module

public import Pipeline.KPoly
public import Pipeline.CornerPos

@[expose] public section

/-!
# Strict positivity from the corners of a box, for polynomials over an exact field

`KPoly.cornerPos_sound` is `NPoly.cornerPos_sound` for the coefficients of `Pipeline.KPoly`: A polynomial with nonnegative
Bernstein coefficients on a box, and with positive values at the corners of the box, is positive on the whole box. The
corners where a variable of `S` is 0 can be left out if these variables are positive at the point in question.
-/

namespace Noperts.Pipeline

namespace KPoly

variable {K : Type} [ExactScalarOps K]

theorem le_length_pad (k n : ℕ) (p : List (KPoly K k)) : n ≤ (pad k n p).length := by
  unfold pad
  rw [List.length_append, List.length_replicate]
  omega

/-- `p` is positive at the corners of the box, except at those where a variable in `S` is 0. -/
def cornerPos : (k : ℕ) → (Fin k → ℕ) → (Fin k → Bool) → KPoly K k → (Fin k → ℚ × ℚ) → Bool
  | 0, _, _, c, _ => decide (0 < @ExactScalarOps.lo K _ c)
  | k + 1, deg, S, p, box =>
    let q := shift k (box 0).1 (box 0).2 (pad k (deg 0 + 1) (p : List (KPoly K k)))
    cornerPos k (Fin.tail deg) (Fin.tail S) (bern k q (q.length - 1)) (Fin.tail box) &&
      ((S 0 && decide ((box 0).1 = 0)) || cornerPos k (Fin.tail deg) (Fin.tail S) (bern k q 0) (Fin.tail box))

/-- Nonnegative Bernstein coefficients and positive corners make `p` positive where the variables in `S` are. -/
theorem cornerPos_sound [ExactScalarVal K] : ∀ (k : ℕ) (deg : Fin k → ℕ) (S : Fin k → Bool) (p : KPoly K k)
    (box : Fin k → ℚ × ℚ) (y : Fin k → ℝ), (∀ i, 0 ≤ (box i).2) → InBox box y → 0 ≤ lowerDeg k deg p box →
    cornerPos k deg S p box = true → (∀ i, S i = true → 0 < y i) → 0 < eval k p y
  | 0, _, _, c, _, _, _, _, _, h, _ => by
    have h1 : 0 < @ExactScalarOps.lo K _ c := of_decide_eq_true h
    exact lt_of_lt_of_le (by exact_mod_cast h1) (@ExactScalarVal.lo_le_val K _ _ c)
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
    set q := shift k lo h (pad k (deg 0 + 1) (p : List (KPoly K k))) with hqdef
    have hl' : 0 ≤ minList ((List.range q.length).map fun i => lowerDeg k (Fin.tail deg) (bern k q i) (Fin.tail box)) := hl
    have hc' : (cornerPos k (Fin.tail deg) (Fin.tail S) (bern k q (q.length - 1)) (Fin.tail box) &&
      ((S 0 && decide ((box 0).1 = 0)) ||
        cornerPos k (Fin.tail deg) (Fin.tail S) (bern k q 0) (Fin.tail box))) = true := hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc'
    obtain ⟨hlast, hfirst⟩ := hc'
    show 0 < horner (fun q => eval k q (Fin.tail y)) (y 0) (p : List (KPoly K k))
    rw [← horner_pad k (deg 0 + 1) (p : List (KPoly K k)), hx, horner_shift, horner_eq_sum]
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

end KPoly

end Noperts.Pipeline
